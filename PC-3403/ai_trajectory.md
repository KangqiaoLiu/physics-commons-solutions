# AI trajectory (redacted excerpts): PC-3403

Source: user-provided ChatGPT conversation export, dated 2026-12-07. These are selected excerpts from the earlier scientific investigation, with local file links and unrelated private details redacted. They are not a complete session or a raw tool-call export. Subsequent analytical developments and actual verification commands are described in `log.md`.

## Prompt:
2026/12/7 21:01:45

fine, do the second

---

PC-3403 已经单独推进完毕。这次除了完成一般性的有限采样稳定性定理，还得到了一个更有物理意义的结果：**精确计算量子比特在目标态附近的单步收缩因子，并证明过大的采样间隔会使单步收缩失效。**

**下载 PC-3403 完整研究报告及源码 ZIP [local file link redacted]**

英文完整证明 [local file link redacted] · README [local file link redacted] · 投稿草稿 [local file link redacted]

## 1\. 一般有限采样稳定性定理

对于具有凸 Lyapunov 函数、固定测量扩散系数及 Lipschitz 连续反馈控制的有限维开放量子系统，证明了精确有限时间量子测量仪器（quantum instrument）满足

$$
\boxed{
\mathbb E[V_{k+1}\mid\mathcal F_k]
\leq
\left(e^{-\lambda\Delta}
+C\Delta^{3/2}\right)V_k.
}
$$

其中 $\lambda$ 是连续时间系统的收敛率，$\Delta$ 是采样间隔，$C$ 具有显式解析表达式。

由此得到保证指数稳定性的充分采样间隔上界：

$$
\boxed{
\Delta_{\max}=
\min\left\{
T,\frac{\lambda^2}{4C^2e^{2\lambda T}}
\right\}.
}
$$

以及有限采样条件下的收敛速率下界：

$$
\lambda_{\mathrm{eff}}(\Delta)
\geq\lambda-Ce^{\lambda T}\sqrt{\Delta}.
$$

这个定理直接适用于依据有限时间积分测量记录得到的精确 Bayesian 条件态，同时允许测量与 Hamiltonian 演化不对易。

## 2\. 更强的量子比特稳定性定理

具体模型包含自发衰减、连续 $Z$ 测量以及依赖条件态的 Hamiltonian 反馈。

反馈 Hamiltonian 为

$$
H_k=\frac g2(y_kX-x_kY),
$$

其中 $g$ 为反馈增益，$x_k,y_k$ 为最近一次采样得到的 Bloch 向量横向分量。

选取 Lyapunov 函数

$$
V(\boldsymbol r)=x^2+y^2+(1-z)^2,
$$

连续时间反馈系统具有收敛率

$$
\lambda=\min\{\gamma+2g,\ 2\gamma-16\kappa\},
$$

其中 $\gamma$ 是自发衰减率，$\kappa$ 是测量强度。

对于有限采样系统，我们得到了更加精确的全局收缩上界：

$$
\boxed{
q(\Delta)=e^{-\lambda\Delta}
+\frac{2gK}{\lambda^2}
\left(\lambda\Delta-1+e^{-\lambda\Delta}\right).
}
$$

这里 $K$ 完全由物理参数决定。因此，

$$
\boxed{\Delta_{\max}=\frac{\lambda}{2gK}}
$$

是保证指数收敛的一个显式充分上界，并且收敛率满足

$$
\lambda_{\mathrm{eff}}(\Delta)
\geq\lambda-gKe^{\lambda T}\Delta.
$$

收敛率下界对采样间隔的依赖由一般定理中的 $O(\sqrt{\Delta})$ 改进为 $O(\Delta)$。

## 3\. 本轮最重要的新增结果：精确局部收缩因子

通过对未归一化随机主方程进行解析求解，并利用 Brownian bridge 对有限时间积分测量记录取条件平均，严格得到了目标态附近的单步演化：

$$
\begin{aligned}
\mathbb E V(\boldsymbol r_{k+1})
={}&R_\perp(\Delta)(x_k^2+y_k^2)\\
&+R_z(\Delta)(1-z_k)^2+o(V_k).
\end{aligned}
$$

因此，最大的局部单步收缩因子可以精确表示为

$$
\boxed{
R_{\mathrm{loc}}(\Delta)
=\max\{R_\perp(\Delta),R_z(\Delta)\}.
}
$$

其中两个分量均具有解析积分表达式。

进一步证明，当反馈增益满足

$$
g>a,\qquad a=\frac{\gamma}{2}+2\kappa,
$$

且采样间隔满足

$$
\boxed{
\Delta>\frac1a\log\frac{g+a}{g-a},
}
$$

目标态附近某些初态的期望平方距离将在一次反馈更新后增大。

这给出了采样过慢导致单步收缩失效的明确物理机制：当横向相干分量已经越过零点时，控制器仍然保持此前确定的 Hamiltonian，使系统继续偏离目标态。

### 有限采样间隔与单步收缩因子的关系

!全局收缩上界与精确局部收缩因子 [local file link redacted]

蓝色实线为严格的全局上界，橙色实线为精确局部收缩因子。收缩因子低于1时，对应的平方距离在期望意义下减小。

取 $\gamma=1,\kappa=0.025$，得到：

| 反馈增益 $g$ | 连续时间收敛率 | 全局保证稳定的采样区间上端点 | 单步收缩失效的解析阈值 |
|--------|--------|--------|--------|
| 0.2 | 1.4 | 17.73556 | 不适用 |
| 0.8 | 1.6 | 1.38522 | 3.06618 |
| 1.5 | 1.6 | 0.32708 | 1.39842 |

全局稳定区间的端点通过求解解析上界 $q(\Delta)=1$ 得到。

这一结果清楚展示了反馈增益、测量强度、连续时间收敛率以及采样间隔之间的关系，直接回应了 PC-3403 的核心科学问题。

## 4\. 数值验证

连续时间生成元检验

# 30,000

有限采样生成元检验

# 30,000

精确测量映射全局检验

# 56 组

局部收缩因子检验

# 60 组

---

Fourier 积分归一化最大误差

**$6.66\times10^{-16}$**

局部收缩因子积分加密最大差异

**$3.90\times10^{-11}$**

全部程序断言

通过

所有解析结论均独立于数值检验成立。

## 5\. 原创性与投稿成熟度

此次重点核查了七篇相关文献。其中最直接的三篇是：

- Liang et al., arXiv:2609.06111，Section 7.2，明确提出有限采样条件下的闭环稳定性问题。\[[Measurement-Based Feedback of Open Quantum Systems: A Control-Theoretic Review and Tutorial](https://arxiv.org/abs/2609.06111?)\]
- Guilmin, Rouchon and Tilloy, arXiv:2505.20382，推导精确有限时间积分测量对应的量子测量仪器。\[[Time-averaged continuous quantum measurement](https://arxiv.org/html/2505.20382v1?)\]
- Wonglakhon, Chantasri and Wiseman, Phys. Rev. A **114**, 042415 (2026)，研究有限采样条件态的估计误差及高阶量子测量映射。\[[\[2601.10937\] Quantum trajectories for time-binned data and their closeness to fully conditioned quantum trajectories](https://arxiv.org/abs/2601.10937?)\]

我们的新增贡献集中于闭环收敛率的显式估计、量子比特全局稳定性界及精确局部收缩因子。目前针对性的文献调查未发现完全等价的结果。

**按照 Physics Commons 已接收 solution 的实际标准，我认为第二题也已经达到合理的投稿成熟度。**

我将其定位为 partial result，适用于报告中明确规定的反馈控制及测量条件。大采样间隔下的结论严格限定为单步 Lyapunov 收缩失效，尚未证明该区间内的长期动力学不稳定。

官方将 PC-3403 列为 expert review，无需运行官方 checker。提交前仍需独立科学审阅及整理真实 AI 会话记录。正式英文证明、验证源码、数值数据、250 dpi 图片、复现命令及投稿草稿均已包含在完整包中，尚未公开投稿。

## Subsequent review and reproduction (2026-12-08)

The contributor stated that a separate AI reviewer had completed the review of PC-3403 and PC-1325 and supplied the final archives. The contributor supplied the final archive after a separate AI review. It contains the new `verify_independent_stdlib.py` and its recorded output. On 2026-12-08 all three verification programs were rerun in the preparation environment; all assertions passed. The independent standard-library run checked 300 physical initial states, with zero bound violations and maximum near-target sharpness error 1.344242569700782e-6. The separate reviewer’s full session export was not supplied; no transcript of that review is reconstructed. See `final_reproduction.txt` for the actual program outputs. This note is a record of subsequent work, not a verbatim AI transcript.
