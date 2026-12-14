# 面向自主 LLM 推理引擎优化的克制式形式化安全边界：17 条跨框架高含金量 Lean 4 契约

**Peter Zheng**  
*2026 年 12 月*

---

## 摘要

越来越多的大语言模型（LLM）推理引擎开始引入自主编程智能体（Coding Agent）执行递归自我改进（Recursive Self-Improvement, RSI）——自动迭代优化算子、静态图捕获、批调度与 Prefill/Decode（P/D）分离流水线。虽然 Agent 写代码极快，但在 KV Cache 分页、多流同步、异步 P/D 交接、分布式并行切分或投机解码中的细微缺陷，往往会引发静默精度漂移、慢速显存泄露或多卡真机死锁；这类问题常规单元测试极难拦截。然而，若直接对整个推理引擎做全量形式化验证，又会因为证明缓慢、与框架私有细节强耦合而拖垮 RSI 的迭代速度。

本文提出一套**克制式形式化边界方法论**：不对整套引擎做全量证明，而是用**零外部依赖的纯 Lean 4（`v4.36.0`）**在唯一真源库 `formal/ServingSafety.lean` 中提炼出 **17 条高含金量跨框架通用安全契约**，并通过“两条腿走路”与生产代码衔接——（1）纯离散状态机直接编译成零堆分配纯 C 下沉到热路径执行；（2）硬件与多流路径采用**可插拔纯 AST 适配层**（`adapters/deepinfer.py`、`adapters/vllm.py`，零引擎私有 `.lean` 证明文件，直接复用共享 `ServingSafety.olean`）配合**内存反例突变测试**做秒级外部门禁。实测表明，这套 17 定理核心套件在 **2.37 秒**内完成全量验证与公理审计，拦截 **13/13** 故意注入的反例突变，对接真实 `DeepInfer`（`0.28 s`，5/5 突变拦截）与 `vLLM v1`（`0.26 s`，5/5 突变拦截）源码均秒级通过，并精准覆盖了 **8 个曾逃过 CI 单测的 vLLM 真实线上高危 Bug**；结合墙钟时间盈亏平衡分析，我们证明克制的形式化验证不是 RSI 的拖累，而是能够以秒级开销显著加速自主系统优化的安全底座。

---

## 1. 动机：为什么全量验证会拖慢 RSI，而 ~17 条核心契约能加速它

在自主 RSI 闭环（`Goal → Agent Trial → 独立 Verifier → Hill Sampling`）中，一次多卡 NPU/GPU 死锁或静默 KV 页泄露浪费的集群排查时间，往往远超 Agent 自身的推理 Token 成本。但把重型形式化方法生搬硬套到高速演进的推理引擎上，通常会在三个地方翻车：

1. **验证耗时杀死迭代速度**：引入重型数学库（如 Mathlib）或堆砌数百条框架私有定理，会把 CI 反馈从秒级拉长到分钟级，直接卡死 Agent 探索节奏。
2. **规格与实现脱节（“两张皮”问题）**：手工抄写的 Lean 模型在 Agent 高频改代码几天后就会与 Python/C++/Rust 生产实现分家，出现“定理全绿、线上照炸”的假门禁。
3. **Agent 奖励作弊（Reward Hacking）**：若不设防，Agent 遇到证不出来的定理极易偷塞 `sorry`（`sorryAx`）或自定义 `axiom` 糊弄过关。

因此，我们的核心工程原则是**克制**：
> **在 RSI 基础设施里用 Lean 4 的目的是加快安全优化的速度。** 将契约规模严格控制在 **15–20 条高含金量跨框架通用不变量**，专门守住“一旦出错即卡死、泄露、越界、丢 token、静默漂移”的底线，把静态 import 检查留给普通 linter、把易变的硬件性能启发式留在软知识库，把验证压在几秒内。

### 1.1 为什么选 Lean 4？（对比单测 / Fuzz / TLA+ / SMT）

为什么不直接用单元测试、模糊测试（Fuzzing）、TLA+ 或 Z3（SMT 求解器）？在自主 RSI 闭环里，Lean 4 同时具备四项难以替代的优势：

| 手段 | 全称覆盖（$\forall$ 无穷输入） | 直接编译下沉生产代码 | 秒级确定性反馈 | 防 Agent 作弊 & 模型友好度 |
| :--- | :---: | :---: | :---: | :---: |
| **单测 / Fuzz** | 仅有限抽样（易漏边界 shape/rank） | 无 | 快，但难复现多流并发时序 | Agent 易针对样例过拟合 |
| **TLA+ / Z3 (SMT)** | 有界检验 / 依赖求解器可判定性 | 否（手写重写易两张皮） | 改写法易触发求解器超时抖动 | 规格与代码漂移风险高 |
| **Lean 4（零 Mathlib）** | **严格全称数学证明** | **是（纯 C ABI 零依赖下沉）** | **~2.4 秒全量 / ~0.27 秒适配层** | **`#print axioms` + 元编程审计 + LLM 掌握度最高** |

具体而言，这 17 条契约精准拦截了 5 类常规单测很难抓到、一上多卡真机就是半小时级事故的高危问题：
1. **多流并发死锁与读脏数据**：侧流漏掉 `wait_event` 或退出前漏排空输出 Event，导致 16+ 卡压测随机 watchdog 卡死。
2. **KV 越界、前缀缓存跳块/未满块复用与慢速孤儿页泄露**：对齐公式差 1 越界、前缀缓存复用未填满的尾部块、分配到第 `k` 页 OOM 时未回滚前 `k-1` 页、或未收退役回执就提前复用物理页。
3. **Chunked Prefill 调度超额与重入**：已结束请求被重复塞回 batch，或单步批调度总 token 超出 `max_num_batched_tokens`。
4. **分布式并行切分错位与 MoE EP 丢 token**：PP 流水线 stage 边界漏层/重层、交错 CP/DCP 索引不可逆，或 MoE All-to-All `dispatch/combine` 超过 expert capacity 或静默丢失 token。
5. **投机解码静默分布漂移与假证明作弊**：拒绝采样残差公式写反导致静默掉精度，或 Agent 偷塞 `sorry` / 自定义 `axiom` 绕过门禁——由 `#print axioms` 秒级拦截。

---

## 2. Lean 4 与真实生产代码的“两条腿”衔接

推理引擎里的逻辑天然分为两类，不能一刀切：

1. **纯离散状态机与算术**（调度准入、KV 页记账、路由决胜）：直接用 Lean 4 编写，编译生成**零动态内存分配、零外部依赖的纯 C 文件**（如 `dispatch.inc`、`token_pages.c`），通过纯 C ABI 编进 Rust/Python 扩展跑在线上热路径。生产环境不装 Lean；CI 每次重新生成做逐字节 diff，服务启动时校验策略 SHA-256 摘要，彻底消灭“两张皮”。
2. **硬件、多流与框架耦合路径**（Paged KV 寻址、CUDA/ACL 多流事件、并行切分、拒绝采样）：不强行用 Lean 重写，而是由 CI **直接解析 Python/C++/Rust 生产源码 AST 提取定义**，用 `#print axioms` 严禁 `sorryAx` 与自定义公理，并执行**内存反例突变测试（In-Memory Mutation Check）**——在内存里故意把生产公式改坏（如 `<` 改 `<=`、删掉对齐项或 `wait_event`），验证对应的 Lean 定理**必须报错拦下**。

对于静态证明无法独自覆盖的并发交错与跨进程边界，CI 还会拉起真实 Rust 前端和 P/D 路由并发跑 32 条请求，把真实运行轨迹喂进 Lean 内核做逐条回放对账。

---

## 3. 17 条高含金量跨框架通用安全契约

在现代 LLM 推理引擎（vLLM、SGLang、DeepInfer 及各类生产 NPU/GPU 运行时）中，反复出现的高危灾难性故障高度集中在 **4 大类共 17 条跨框架通用定理**（唯一真源实现见 [`formal/ServingSafety.lean`](../formal/ServingSafety.lean)，零外部依赖）：

### 3.1 第一类：KV 分页、前缀缓存与生命周期（5 条）
- **`align_exact`**：向上对齐公式 `((n + a - 1) / a) * a` 同时满足整除 `a`、覆盖 `n`、且为最小覆盖倍数（零显存浪费）。
- **`paged_slot_roundtrip`**：Paged KV 寻址 `blockId * blockSize + offset` 在 `offset < blockSize` 时严格可逆，杜绝写串块。
- **`swa_covers_window_and_rollback`**：滑窗（SWA）与投机回滚预算在关闭时为 `0`，开启时严格覆盖 `window + rollback`。
- **`prefix_cache_contiguous_full`**：前缀缓存命中只允许从第 `0` 块起连续命中完整填满（`numTokens = blockSize`）的块，杜绝跳块复用与未满尾块污染。
- **`kv_lifecycle_safe`**：物理 KV 页回收必须同时满足 `refCount = 0 ∧ ¬pinned ∧ retirementReceipt = true`；多页分配在第 `k` 页失败时原子回滚前 `k` 页，保证零孤儿页。

### 3.2 第二类：调度进度、多流 Event 同步与异步 P/D 交接（7 条）
- **`chunked_prefill_progress_safe`**：单请求满足 `computed + scheduled ≤ totalTokens`，已结束请求必调度 `0` token，单步批调度总 token 严格不超过 `maxBatchedTokens`。
- **`stream_enter_waits_pending`、`stream_copy_preserves_order`、`stream_exit_drains_all_outputs`**：进入侧流前必等全部前置 producer event，异步拷贝严格保序（FIFO），退出前排空全部 output event 后主计算流才能恢复——同时防读脏与真机死锁。
- **`batch_exception_no_partial_commit`**：异步拷贝 Batch 中只要有一项出错或 stream 不匹配，零半提交。
- **`stale_receipt_never_changes_state`**：迟到或 generation 不匹配的 P/D 旧回执绝不改写当前活跃请求状态。
- **`missing_rank_holds_source`**：分布式 P/D KV 传输中，只要任一消费 rank 未读完，源端 KV 必须继续持有。

### 3.3 第三类：分布式并行切分与 MoE EP 守恒（4 条）
- **`world_size_covers_mesh`**：任意合法 `(pp, dp, tp)` 坐标严格落在 `[0, pp·dp·tp)` 内。
- **`cp_rank_bijective`**：交错 CP/DCP 分片 `(owner, localOffset) ↔ globalPos` 严格双射，唯一归属且可逆。
- **`pp_partition_exact`**：流水线并行层切分相邻阶段无缝衔接（`stageEnd r = stageStart (r + 1)`），从第 `0` 层开始覆盖全部 `numLayers` 层，无空洞无重叠。
- **`moe_ep_token_conservation`**：MoE EP All-to-All 分发确保每个 expert 接收量不超过 `capacity`，且 `dispatched + dropped = total` 严格守恒（杜绝静默丢 token 与缓冲越界）。

### 3.4 第四类：投机解码无损拒绝采样（1 条）
- **`spec_lossless_sampling`**：投机接受质量 `min(p, q)` 不超过草稿或目标概率，且满足 `min(p, q) + max(0, p - q) = p`，保证拒绝采样与目标模型分布无损等价。

---

## 4. 实证评估

### 4.1 独立 17 定理套件、零重复纯适配层与反例突变测试
在普通笔记本（Apple Silicon，纯 Lean `v4.36.0`，零 Mathlib）上实测：
- **核心 17 条定理验证 + 公理审计**：**2.37 秒**（零 `sorryAx`，仅依赖标准内核公理 `propext`、`Classical.choice`、`Quot.sound`）。
- **13 组内存反例突变测试**：**9.64 秒**，100% 拦截覆盖全部 4 大类的故意破坏（对齐漏加、Paged 槽位截断、SWA 回滚预算漏算、前缀缓存复用未满尾块、无回执释放页、Chunked Prefill 重调已结束请求、侧流漏 `wait_event`、Batch 异常半提交、旧 P/D 回执改状态、缺 rank 提前放源、PP 阶段差 1 越界、MoE EP 超容量越界、投机残差写反）。
- **零重复纯适配层实测（直接复用预编译 `ServingSafety.olean`，零引擎私有 `.lean` 文件）**：
  - `adapters/deepinfer.py` 对接真实 `deepseek-ai/DeepInfer`：**7/7** 精化绑定 **0.28 秒**通过，**5/5** 生产源码突变 **1.50 秒**全拦。
  - `adapters/vllm.py` 对接真实 `vllm-project/vllm`（v1 core）：**5/5** 精化绑定 **0.26 秒**通过，**5/5** 生产源码突变 **1.35 秒**全拦。

### 4.2 真实历史事故回放：8 个 vLLM 线上高危 Bug
为验证这 17 条通用契约拦截的是**真实逃过 CI 单测的线上高危事故**而非人工构造的玩具样例，我们梳理了开源推理引擎 **vLLM** 的真实 Bugfix 历史，挑出 8 个典型生产事故与对应契约一一映射：

| # | 真实 vLLM PR（Commit） | 真实线上根因（取自原始 Commit Diff） | 命中的通用契约 |
| :-: | :--- | :--- | :--- |
| 1 | **#32255** (`8e32690869`) | 异步 KV 加载中被 abort 的请求在传输完成前提前释放 KV block，导致 KV 数据写花 | `kv_lifecycle_safe` |
| 2 | **#33377** (`fbb3cf6981`) | 异步调度 + 请求 abort + 异步 KV 传输叠加，迟到回执触发 KV block double-free | `stale_receipt_never_changes_state`、`kv_lifecycle_safe` |
| 3 | **#34866** (`59965affbd`) | `_dummy_run` 漏掉 `prepare_inputs_event` 同步，在异步 H2D DMA 仍在读时覆写 pinned buffer | `stream_enter_waits_pending`、`stream_exit_drains_all_outputs` |
| 4 | **#28430** (`e605e8e323`) | Shared Expert 侧流 overlap 跨流同步协议错误引发竞态 | `stream_enter_waits_pending`、`stream_exit_drains_all_outputs` |
| 5 | **#28951** (`c0c2dd1e0b`) | KV Offload 加载非整块（partial）CPU block 时块边界处理错误 | `align_exact` |
| 6 | **#30887** (`b5545d9d5c`) | Triton Attention 核函数在滑窗（SWA）场景下越界读取窗口外 V block | `swa_covers_window_and_rollback` |
| 7 | **#23829** / **#29845** | 投机解码 `sample_recovered_tokens` 恢复分布竞态 & padded 接受率算错 | `spec_lossless_sampling` |
| 8 | **#33701** (`02080179a3`) | 流水线并行（PP）与异步调度叠加触发多 rank 广播死锁 | `pp_partition_exact` + 异步交接契约 |

上述 6 类典型事故模式均已作为具名反例内置在 `formal/check_contracts.py --mutation-check` 中，任何人均可秒级复现 Lean 4 拦截过程。

---

## 5. Lean 真的能加快 RSI 的速度吗？

评审者最常问的一个核心问题是：引入形式化验证到底是在**加速**还是在**拖慢** RSI 闭环？我们的回答是：**能加快，但前提是克制（~20–25 条通用不变量、反馈 <10 秒）。**

### 5.1 墙钟时间盈亏平衡模型
考察一轮 RSI 迭代（`Agent Trial → 门禁 → 真机 Verifier`）。设：
- $T_{\text{lean}}$ 为本地 Lean 验证耗时（$0.55\text{–}6\text{ s}$）；
- $T_{\text{hw}}$ 为一轮真机 Verifier 周期（部署、预热、多波次 NPU/GPU 压测及死锁排查，通常 $20\text{–}45\text{ min}$，即 $1200\text{–}2700\text{ s}$）；
- $p_{\text{bug}}$ 为 Agent 单次改动触碰安全边界缺陷的概率；
- $c_{\text{proof}}$ 为正常性能重构带来的均摊证明维护开销。

每轮 Trial 预期净节省的墙钟时间为：

$$\Delta T_{\text{saved}} = p_{\text{bug}} \cdot T_{\text{hw}} - (T_{\text{lean}} + c_{\text{proof}})$$

在只锁 ~20 条通用安全边界的克制策略下，正常的算子融合、图捕获或启发式调优几乎不触碰这些不变量（$c_{\text{proof}} \approx 0$），且 $T_{\text{lean}} \le 6\text{ s}$。保守取 $T_{\text{hw}} = 1800\text{ s}$（30 分钟）：
- **盈亏平衡点**：$p_{\text{bug}} > 6 / 1800 \approx \mathbf{0.33\%}$——即**每 300 轮 Trial 只要拦住 1 次高危 Bug**，Lean 就开始带来净加速。
- **实际运行区间**：若 $p_{\text{bug}} = 5\%$（每 20 轮踩 1 次坑），平均每轮净省约 $84\text{ s}$；在一轮 400-Trial 战役中可省下约 **9–10 小时集群时间**，这还不算多卡挂死或慢速 KV 泄露引发的多轮人工排查成本。

### 5.2 隐性加速：把模糊真机崩溃换成秒级精准诊断
多流或 KV 分页 Bug 一旦漏进真机，往往只抛出模糊的 watchdog 超时、16 卡 `AICPU` 报错或静默掉点，极易把 Agent 拖进 2–5 轮错误根因排查；Lean 在 1–6 秒内于 CPU 上精确定位违背的不变量，同时节约了集群算力与模型宝贵的上下文注意力。

### 5.3 什么时候会拖慢 RSI（与诚实的证据边界）
一旦定理失控膨胀到 200+ 条框架私有细节，$c_{\text{proof}}$ 会急剧上升——无害的性能重构频频撞碎脆弱引理，Lean 就会从加速器退化成阻力。将契约严格收敛在 **20 条通用安全边界**，正是为了彻底规避这一问题。

我们同时坦诚说明：**目前尚未进行 400 轮真机 RSI 战役“开 Lean vs 关 Lean”的随机对照 A/B 实验**（成本需数百加速卡小时）。上述加速结论建立在（1）解析盈亏平衡模型（$p_{\text{bug}} > 0.33\%$）、（2）实测 0.55–5 秒本地验证耗时，以及（3）vLLM 真实历史线上事故回放之上。

---

## 6. 讨论：历史经验分层与选择性 Lean 化

在自主 RSI 平台的经验库（`Recipe KB`）中，历史经验天然分为两层，绝不能一概塞进 Lean：
- **软性能启发式**（例如某卡型下的最优 tile 尺寸、图捕获阈值、batch 甜点区间）：属于硬件相关的统计规律，硬写成 Lean 公理反而会锁死过时经验、扼杀 RSI 搜索空间——**违反它会变慢的经验留在软知识库**。
- **硬正确性安全红线**（例如 KV 对齐、前缀缓存连续性、多流排空、MoE EP token 守恒）：属于跨硬件跨模型的逻辑真理——**违反它会算错/崩溃/踩内存的经验才进 Lean**。

因此，更健康的演进方向是**选择性知识 Lean 化（Selective Knowledge Lean-ification）**：仅将经过反复验证的*正确性硬红线*从 Markdown 文档升级为可机检的 Lean 4 契约（并严守 15–20 条总量预算）。**凡是编译器能在 1 秒内强拦截的安全红线，就不应指望 Agent 读文档自觉遵守。**

---

## 7. 结论

形式化验证不需要覆盖整套 LLM 推理引擎，也不需要为每个引擎重写一套定理库。一套克制的、零依赖的 **17 条高含金量跨框架 Lean 4 唯一真源契约**，配合薄 AST 精化适配层（单引擎 `~0.27 秒`）、严格公理审计与内存反例突变测试，即可在 `DeepInfer`、`vLLM` 等不同推理框架上顺畅迁移，让 AI Agent 跑得既快又稳。
