# AI trajectory (redacted excerpts): PC-1325

Source: user-provided ChatGPT conversation export, dated 2026-12-07. These are selected excerpts from the earlier scientific investigation, with local file links and unrelated private details redacted. They are not a complete session or a raw tool-call export. Subsequent analytical developments and actual verification commands are described in `log.md`.

## Prompt:
2026/12/7 22:12:40

great! evaluate first then challenge the most possible one!加油

---

这次我选择了 **PC-1325：三维超均匀点分布的 BCC 最优性猜想**。

重新评估后，我认为它比剩余几个猜想更适合进行高效率的反例搜索：目标函数明确，晶胞形状和基元位置均可连续优化，而且潜在反例能够严格认证。

不过，本轮研究出现了一个意料之外的方向：虽然没有找到比 BCC 更好的结构，却建立了一个适用于非常广泛的点分布类别的严格全局下界。

## 1\. 本轮核心成果

对于任意单位数密度、局部具有有限二阶矩的三维平稳点过程，定义

$$
B=\lim_{T\to\infty}
\frac1{T-1}\int_1^T
\frac{\operatorname{Var}N(R)}{R^2}\,dR.
$$

只要该极限有限，我们就有经过精确有理数运算认证的不等式：

$$
\boxed{B>0.79785.}
$$

与此同时，我独立认证了 BCC 的上界：

$$
\boxed{B_{\mathrm{BCC}}<0.80865104.}
$$

### 全局最优值目前所在的区间

```svg
<svg viewBox="0 0 330 103" width="100%" xmlns="http://www.w3.org/2000/svg"><rect x="20" y="31" width="290" height="15" rx="4" fill="#94a3b8" opacity=".14" /><rect x="134" y="31" width="157" height="15" rx="3" fill="#64748b" opacity=".5" /><line x1="134" y1="21" x2="134" y2="61" stroke="#2563eb" stroke-width="2" /><line x1="291" y1="21" x2="291" y2="61" stroke="#16a34a" stroke-width="2" /><text x="130" y="14" text-anchor="end" font-size="11" fill="#2563eb">严格下界</text><text x="309" y="14" text-anchor="end" font-size="11" fill="#16a34a">BCC</text><text x="130" y="76" text-anchor="end" font-size="11" fill="currentColor">0.79785</text><text x="309" y="76" text-anchor="end" font-size="11" fill="currentColor">0.808651</text><text x="213" y="99" text-anchor="middle" font-size="10" fill="currentColor">尚未排除的区间</text></svg>
```

# 98.66%

严格全局下界至少达到 BCC 方差系数的 98.66%。

这意味着，即使未来真的发现反例，它相对于 BCC 的方差系数改善幅度也必然小于 **1.34%**，在上述平稳点过程类别中成立。

而且，这个下界不限制点阵必须具有周期性、晶格结构或者有限数量的基元。

## 2\. 物理机制与解析证明

对于平稳点过程，记其密度涨落的谱测度为 $\nu$。球形观测窗口的 Fourier 变换给出精确关系：

$$
B=8\pi^2\int_{\mathbb R^3\setminus\{0\}}
\frac{\mathrm d\nu(\boldsymbol k)}{|\boldsymbol k|^4}.
$$

这表明，小波数密度涨落对于渐近粒子数方差具有很大的权重。

我们构造了一个径向检验函数 $f$，满足

$$
f(\boldsymbol r)\geq0,\qquad
\widehat f(\boldsymbol k)
\leq\frac{8\pi^2}{|\boldsymbol k|^4}.
$$

结合点过程二阶矩测度的非负性，可以严格证明

$$
\boxed{
B\geq f(0)-\int_{\mathbb R^3}f(\boldsymbol r)
\,\mathrm d^3\boldsymbol r.
}
$$

随后将检验函数的构造转化为多项式优化问题，并利用 Bernstein 多项式的系数完成全参数域的精确符号认证。

最终认证的下界约为

$$
B_{\rm lower}=0.7978562815615872.
$$

其物理意义在于，离散粒子自身产生的密度关联以及粒子对分布的非负性，共同限制了系统能够抑制长波密度涨落的程度。

## 3\. 晶胞形状与基元位置的联合优化

本轮进行了28组独立优化，允许晶胞发生一般形变，并同时优化最多16个基元的位置。

代表性晶体结构的渐近方差系数，越小越好

所有候选结构均使用更高精度的 Ewald 求和重新计算。目前没有发现低于 BCC 的结构。

## 4\. 严格计算认证

| 验证项目 | 结果 |
|--------|--------|
| Fourier 空间 Bernstein 系数认证 | 13项 |
| 实空间 Bernstein 系数认证 | 324项 |
| 优化梯度有限差分最大误差 | $6.03\times10^{-10}$ |
| 精确有理数验证 | 全部通过 |
| 下界与 BCC 上界之比 | 98.6651% |

精确证明的验证程序仅依赖 Python 标准库，无需浮点优化软件。

## 5\. 完整研究材料

**下载 PC-1325 完整研究报告、计算证书及源码 [local file link redacted]**

英文完整证明 [local file link redacted] · README [local file link redacted] · 投稿草稿 [local file link redacted]

本轮没有推翻原猜想，但取得了一个具有独立科学意义的全局下界。其适用范围包括平稳点过程，以及具有相应平稳空间平均表示的确定性点分布。一般确定性点分布仍需进一步处理。原创性有待独立核查，部分数值优化尚未完全收敛，官方反例 checker 未运行。


## Follow-up on 2026-12-08 (redacted summary of actual run)

The contributor supplied the requested official task packages (message: “来了”). After reading the official checker, the assistant reported: “PC-1325 的 checker 只认证优于 BCC 的周期点阵，并不检查我们的全局下界。” The original exact rational verification was repeated successfully. The actual unmodified official checker returned L2 for the BCC reference only, and L0 for the lower-bound research directory because `pattern.json` was absent. The outputs are preserved separately. The lower-bound proof and certificate are unchanged.

## Subsequent review and reproduction (2026-12-08)

The contributor stated that a separate AI reviewer had completed the review of PC-3403 and PC-1325 and supplied the final archives. The contributor supplied the final archive after a separate AI review. The supplied archive contains the same proof, certificate and verification materials as the preceding official-scope version. On 2026-12-08 the exact rational verifier was rerun; all 1,996 sign checks and bound assertions passed. The separate reviewer’s full session export was not supplied; no transcript of that review is reconstructed. See `final_reproduction.txt` for the actual program outputs. This note is a record of subsequent work, not a verbatim AI transcript.
