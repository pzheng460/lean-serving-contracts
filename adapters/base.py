"""Shared engine adapter abstractions, AST helpers, and ServingSafety.lean runner.

Architecture:
  - `formal/ServingSafety.lean` is the SINGLE source of truth for all Lean 4 proofs.
  - Each engine adapter (`adapters/deepinfer.py`, `adapters/vllm.py`, ...) contains
    ZERO engine-specific `.lean` proof files. It only extracts AST expressions/guards
    from production sources and emits a thin refinement binding that directly imports
    and reuses theorems from `ServingSafety`.
"""

from __future__ import annotations

import ast
import os
import re
import shutil
import subprocess
import tempfile
import time
from abc import ABC, abstractmethod
from dataclasses import dataclass
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
SERVING_SAFETY_LEAN = REPO_ROOT / "formal" / "ServingSafety.lean"


@dataclass(frozen=True)
class MutationCase:
    rel_path: str
    old: str
    new: str
    expected_contract: str


def find_lean_binary(explicit: str | None = None) -> str:
    if explicit:
        return explicit
    for cand in (
        shutil.which("lean"),
        str(Path.home() / ".elan" / "bin" / "lean"),
    ):
        if cand and Path(cand).exists():
            return cand
    raise FileNotFoundError(
        "Lean 4 binary not found. Install elan/lean or pass --lean /path/to/lean."
    )


def find_func(tree: ast.AST, name: str, class_name: str | None = None) -> ast.FunctionDef:
    if class_name is not None:
        for node in ast.walk(tree):
            if isinstance(node, ast.ClassDef) and node.name == class_name:
                for item in node.body:
                    if isinstance(item, ast.FunctionDef) and item.name == name:
                        return item
        raise ValueError(f"method {class_name}.{name!r} not found")
    for node in ast.walk(tree):
        if isinstance(node, ast.FunctionDef) and node.name == name:
            return node
    raise ValueError(f"function {name!r} not found")


def ast_to_lean_nat(expr: ast.expr) -> str:
    if isinstance(expr, ast.Constant) and isinstance(expr.value, int):
        return str(expr.value)
    if isinstance(expr, ast.Name):
        return expr.id
    if (
        isinstance(expr, ast.Attribute)
        and isinstance(expr.value, ast.Name)
        and expr.value.id == "self"
    ):
        return expr.attr
    if isinstance(expr, ast.BinOp):
        left = ast_to_lean_nat(expr.left)
        right = ast_to_lean_nat(expr.right)
        ops = {
            ast.Add: "+",
            ast.Sub: "-",
            ast.Mult: "*",
            ast.FloorDiv: "/",
        }
        op = ops.get(type(expr.op))
        if op is None:
            raise ValueError(f"unsupported binary op: {type(expr.op).__name__}")
        return f"({left} {op} {right})"
    if isinstance(expr, ast.Call) and isinstance(expr.func, ast.Name) and expr.func.id == "max":
        a, b = (ast_to_lean_nat(arg) for arg in expr.args)
        return f"(max {a} {b})"
    raise ValueError(f"unsupported expression: {ast.dump(expr)}")


def compile_serving_safety(lean_bin: str, out_dir: Path) -> None:
    """Compile the single shared `formal/ServingSafety.lean` library once."""
    dst = out_dir / "ServingSafety.lean"
    dst.write_text(SERVING_SAFETY_LEAN.read_text(encoding="utf-8"), encoding="utf-8")
    subprocess.run(
        [lean_bin, "-o", str(out_dir / "ServingSafety.olean"), "ServingSafety.lean"],
        cwd=out_dir,
        check=True,
        capture_output=True,
        text=True,
    )


class EngineAdapter(ABC):
    name: str
    source_files: tuple[str, ...]
    # Maps adapter binding theorem name -> universal ServingSafety theorem(s) reused
    reused_contracts: tuple[str, ...]

    @abstractmethod
    def emit_binding_lean(self, sources: dict[str, str]) -> str:
        """Emit a thin Lean refinement module that `import ServingSafety` and binds
        extracted production ASTs directly to universal theorems in `ServingSafety`."""

    @abstractmethod
    def mutations(self) -> list[MutationCase]:
        """Return in-memory negative-control mutations that must fail Lean verification."""

    def load_sources(self, repo_root: Path) -> dict[str, str]:
        sources: dict[str, str] = {}
        for rel in self.source_files:
            path = repo_root / rel
            if not path.is_file():
                raise FileNotFoundError(
                    f"[{self.name}] required source file missing: {path}"
                )
            sources[rel] = path.read_text(encoding="utf-8")
        return sources

    def _verify_in_dir(
        self,
        lean_bin: str,
        work_dir: Path,
        sources: dict[str, str],
        expect_fail_contract: str | None = None,
    ) -> float:
        t0 = time.perf_counter()
        binding_lean = self.emit_binding_lean(sources)
        audit = "\n".join(f"#print axioms AdapterBinding.{t}" for t in self.reused_contracts)
        (work_dir / "AdapterBinding.lean").write_text(
            binding_lean + "\n" + audit + "\n", encoding="utf-8"
        )
        res = subprocess.run(
            [lean_bin, "AdapterBinding.lean"],
            cwd=work_dir,
            env={**os.environ, "LEAN_PATH": str(work_dir)},
            capture_output=True,
            text=True,
        )
        elapsed = time.perf_counter() - t0

        if expect_fail_contract is not None:
            if res.returncode == 0:
                raise AssertionError(
                    f"[{self.name}] Negative control FAILED: mutation did not break {expect_fail_contract}!"
                )
            return elapsed

        if res.returncode != 0:
            raise RuntimeError(
                f"[{self.name}] Lean refinement verification failed:\n{res.stdout}\n{res.stderr}"
            )

        proved = set()
        for thm_name, axioms in re.findall(
            r"^'AdapterBinding\.(\w+)' (.+)$", res.stdout, re.M
        ):
            if axioms != "does not depend on any axioms" and not re.fullmatch(
                r"depends on axioms: \[(?:propext|Classical\.choice|Quot\.sound)"
                r"(?:, (?:propext|Classical\.choice|Quot\.sound))*\]",
                axioms,
            ):
                raise RuntimeError(
                    f"[{self.name}] Forbidden axiom in {thm_name}: {axioms}"
                )
            proved.add(thm_name)
        if proved != set(self.reused_contracts):
            raise RuntimeError(
                f"[{self.name}] Audited bindings mismatch: {proved ^ set(self.reused_contracts)}"
            )
        return elapsed

    def verify(
        self,
        lean_bin: str,
        repo_root: Path,
        mutate: bool = False,
    ) -> tuple[float, tuple[int, float] | None]:
        sources = self.load_sources(repo_root)
        with tempfile.TemporaryDirectory() as td:
            work_dir = Path(td)
            compile_serving_safety(lean_bin, work_dir)
            dt = self._verify_in_dir(lean_bin, work_dir, sources)
            mut_result = None
            if mutate:
                cases = self.mutations()
                mut_t = 0.0
                for case in cases:
                    src = sources[case.rel_path]
                    if case.old not in src:
                        raise RuntimeError(
                            f"[{self.name}] Mutation anchor not found in {case.rel_path}: {case.old!r}"
                        )
                    mutated = dict(sources)
                    mutated[case.rel_path] = src.replace(case.old, case.new, 1)
                    mut_t += self._verify_in_dir(
                        lean_bin, work_dir, mutated, expect_fail_contract=case.expected_contract
                    )
                mut_result = (len(cases), mut_t)
            return dt, mut_result
