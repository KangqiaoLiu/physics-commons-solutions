# AI Trajectory (Redacted) — Physics Commons PC-2100

- **Source:** Redacted excerpt from the ChatGPT session export (`AI-trajectory_GPT.md`, exported 2026-12-07 23:05:36)
- **Model:** ChatGPT (`gpt-6-2-thinking`)
- **Scope:** Conjecture screening and derivation/verification of the counterexample for **PC-2100** (unrelated problem discussions, private session URLs, internal collaborator nicknames, and sandbox file links have been redacted). This is a redacted chat transcript with selected progress updates summarized; it does not contain the complete raw tool-call and tool-output record.

---

## Turn 1 — Conjecture Screening & Initial PC-2100 Construction

### Prompt (2026/12/7 21:36:00)

很好，这三题暂时会交给[redacted]来。现在你可以进行下面这个事情。去找题库里的conjecture，把你看着觉得有希望challenge或者找到反例的，挑出来，不管方向。

### Response (2026/12/7 21:36:03 · gpt-6-2-thinking)

这轮我会放开领域限制，重点寻找可以通过极端参数、最小系统、特殊几何构型或严格数值证书推翻的猜想，并区分真正可能被反驳的题目和已经有人完成反驳的题目。

题库中共有 685 道标为 conjecture 的问题，其中 683 道尚未标为 solved。我已排查一批全称命题，接下来会重点看它们是否允许有限尺寸反例，以及已有文献和社区投稿是否已经覆盖反驳路线。

> **构造调度反例**
>
> 我发现一个更具体的方向：让每个时间块以固定概率执行覆盖全图的良好调度，否则反复作用于同一条边。坏调度虽概率多项式衰减，却可能让碰撞量远大于指数基准。
>
> **完善反例结构**
>
> 我正在把构造简化为两种交替匹配：每层随机选择其中一种，任意切分在固定窗口内都有至少一半概率被跨越；连续选择同一匹配的稀有事件仍会导致碰撞量显著偏大，从而挑战原指数结论。

这轮我把方向限制完全取消了。重新读取了 Physics Commons 的官方题库：1,936 道 Founding 问题中有 **685 道 conjecture，其中683道尚未标为 solved**。另外还检查了85道项目自有问题中明确允许反例的题目。

我优先选择具有明确全称命题、可以构造特殊模型、能够严格认证反例的问题。涉及热力学极限的猜想，也要求存在一条能够从有限模型推进至严格渐近结论的路线。

筛选过程中，已经出现了一个非常有希望的解析反例，值得立即列为第一优先级。

#### 第一题：PC-2100，随机量子线路的反集中性

- Reference: https://openrsi.foundation/openrsi-physics/#commons/p/PC-2100

这个问题来自 Dalzell、Hunter-Jones 和 Brandão 发表于 *PRX Quantum* **3**, 010333 (2022) 的论文（https://arxiv.org/abs/2011.12277 ; https://journals.aps.org/prxquantum/pdf/10.1103/PRXQuantum.3.010333#page=11 ）。作者在 Conjecture 1 中猜想，只要随机量子线路满足其 regularly connected 条件，就能将达到反集中性所需的门数上界从 $O(n^2)$ 改进为 $O(n\log n)$。

我发现了一个非常简单的候选反例。

考虑偶数个量子比特组成的一维环。定义两个最近邻完美匹配：

$$
A=\{(1,2),(3,4),\ldots,(n-1,n)\},
$$

$$
B=\{(2,3),(4,5),\ldots,(n,1)\}.
$$

每一层独立地以相同概率选择匹配 $A$ 或 $B$，并在所有选中的边上施加独立 Haar 随机双量子比特门。

每层随机选择一个匹配。两个匹配的并集构成连通环，但连续多层选择同一匹配时，各量子比特对始终相互独立。

由于两个匹配的并集连通，这个线路满足原论文 Definition 5 中的 regularly connected 条件，且每个量子比特在每层都参与一次量子门演化。

然而，连续 $d$ 层都选择匹配 $A$ 的概率是 $2^{-d}$。在该事件下，整个量子态仍然是 $n/2$ 个独立的双量子比特随机纯态的张量积。

因此，平均碰撞概率满足

$$
Z\geq 2^{-d}\left(\frac25\right)^{n/2}.
$$

全局 Haar 随机态的碰撞概率为

$$
Z_H=\frac{2}{2^n+1}.
$$

两者之比满足

$$
\boxed{
\frac{Z}{Z_H}\geq
2^{-d-1}\left(\frac85\right)^{n/2}.
}
$$

当 $d=O(\log n)$ 时，右侧随系统尺寸指数增长。由于双量子比特门的总数为 $s=nd/2$，该构造实际上给出了

$$
s_{\rm AC}=\Omega(n^2).
$$

**这直接挑战了原论文 Conjecture 1 的一般性结论。** 标准确定性交替匹配的二维线路问题仍需单独研究。

我已经核对原论文的正式定义，社区中暂未检索到 PC-2100 的解答投稿。这是本轮最值得优先完成的题目。

*[Redacted: screening notes for other unrelated conjecture candidates]*

**我尤其建议立即推进 PC-2100。** 它甚至不需要大规模数值计算，而且反例揭示了一个十分清楚的概率机制：即使局域连接性满足统一的概率下界，低概率的长期重复匹配事件仍然足以支配平均碰撞概率，使反集中性所需门数达到二次量级。这个结果很可能可以整理为一份非常简洁的独立投稿。

---

## Turn 2 — Strengthening the Proof, Exact Crossover & State 2-Design Consequence

### Prompt (2026/12/7 21:44:37)

很好！我们要把这些迅速都收入囊中！do your best！ find the strongest counterexample as you can! if possible, give physical intuition

### Response (2026/12/7 21:44:49 · gpt-6-2-thinking)

我先集中攻克最可能产生严格反例的题目，同时启动小规模可复现的搜索。优先把 PC-2100 的解析反例做完整，再检查[redacted]；所有物理解释都对应明确的数学机制。

PC-2100 的反例现在已经从二次量级下界推进到精确的渐近系数。[redacted]

PC-2100 还能进一步加强：我找到了严格控制“恰好换过一次匹配”的碰撞概率的解析公式。利用它可以把门数的渐近误差从 $O(n\log^2 n)$ 缩小到 $O(n)$，并给出反集中性阈值附近的精确过渡曲线。

> **推演反例构造 & 推导渐近阈值（摘要）**
>
> - 检验随机层数分布、交替电路中的运行次数、碰撞概率，结合二项分布估计临界深度。
> - 分析 PC-2100 精确搜索代码；用交换算符和局部随机化推导纯度递推与上下界，分别控制低运行次数与高运行次数。
> - 核查并确认 PC-2100 官方问题及检查器状态，补充状态 2-design 推论。

#### PC-2100：已经得到严格反例，而且可以确定精确的渐近系数

这是目前最重要的突破。我重新核对了原论文 Definition 5、Theorem 1、Theorem 3 和 Conjecture 1（https://arxiv.org/pdf/2011.12277 ）。我们构造的随机匹配线路确实满足作者正式定义的 regularly connected 条件。

进一步分析发现，不仅可以证明原猜想不成立，还能确定该反例线路达到反集中性所需门数的首项：

$$
\boxed{
s_{\rm AC}
=
\frac14\log_2\!\left(\frac85\right)n^2
+O(n\log^2n).
}
$$

这个结果将原论文一般架构的 $O(n^2)$ 上界证明为不可普遍改进的最优量级。

物理机制是：连续选择同一匹配时，局域量子门虽然不断作用，但量子信息始终无法在不同量子比特对之间传播。这样的线路出现概率随深度指数下降，其碰撞概率相对于全局 Haar 随机态却随量子比特数指数增大。两种指数规律的竞争产生了线性深度、二次门数的反集中性阈值。

##### 更强的结论：精确的反集中性过渡曲线

在后续推导中，我进一步将渐近误差缩小到了 $O(n)$。

令

$$
c=\frac12\log_2\frac85
=0.3390359526.
$$

对于任意满足 $d=cn+O(1)$ 的线路深度，严格成立

$$
\boxed{
\frac{Z(n,d)}{Z_H(n)}
=1+2^{cn-d}+o(1).
}
$$

因此，最终的精确渐近结果为

$$
\boxed{s_{\rm AC}=0.1695179763\ldots\,n^2+O(n).}
$$

而且，结合 Heinrich 等人发表于 *Physical Review Letters* **137**, 050601 (2026) 的最新定理（https://arxiv.org/html/2510.23719v2 ），可以进一步证明该线路达到固定相对误差的近似量子态 2-design 同样需要线性深度。

这个反例具有相当清楚的统计物理意义：典型线路的条件平均碰撞概率在对数深度下已经接近 Haar 值，但罕见线路仍然能够主导整个系综的平均碰撞概率。

- 生成材料：`proof.md`, `submission_draft.md`, `verify.py`, `verification.json`, `verification_output.txt`, `README.md`, `log.md`（[redacted: internal sandbox paths]）
- 全部 234 组精确有理数验证通过。

*[Redacted: exploratory search updates on other unrelated conjectures]*

当前限制是：PC-2100 的官方 Lean checker 针对确定性的二维线路子问题，因此本次一般性反例需要书面证明审核；该 checker 尚未运行。针对性文献调查未发现等价的既有反驳，但仍需独立原创性核查。尚未进行任何公开投稿。

---

## Subsequent Independent Verification

The following result is from the separate AI review supplied by the contributor after the original session.

- Independent review and execution of `verify.py` (Python `fractions.Fraction` exact arithmetic) reproduced all 234 exact assertion groups (`exact_assertion_groups: 234`, `qubit_depth_coefficient: 0.33903595255631885`, `qubit_gate_coefficient: 0.16951797627815943`).
