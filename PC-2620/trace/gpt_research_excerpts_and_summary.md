# AI trajectory (redacted excerpts): PC-2620

Source: user-provided ChatGPT conversation export, dated 2026-12-07. These are selected excerpts from the earlier scientific investigation, with local file links and unrelated private details redacted. They are not a complete session or a raw tool-call export. Subsequent analytical developments and actual verification commands are described in `log.md`.

## Prompt:
2026/12/7 20:52:09

我认为你专心一个一个做可能更好。接下来你专心处理第一题。

---

PC-2620 已经单独推进完毕。这一版新增了一个具有明确物理意义的、对系统尺寸一致成立的弛豫定理，也完成了更加深入的文献核查和独立数值验证。

**下载 PC-2620 完整报告及源码 [local file link redacted]**

英文完整证明 [local file link redacted] · README [local file link redacted] · 投稿草稿 [local file link redacted]

## 1\. 最终模型及核心结论

二维晶格构造示意。水平方向为非互易跃迁，竖直方向为具有亚晶格选择性损耗的 SSH 链。两个空间方向均采用开放边界条件。

对于任意奇数晶格边长 $N\geq3$，我们严格证明存在 $N$ 个角落局域的边界布居模式。所有相关衰减率均可解析求得。

单粒子关联矩阵的衰减率谱

边界与体布居模式之间的衰减率间隔为 $0.6$。计入不同模式之间的相干项后，慢衰减子空间与其余关联矩阵本征算符之间仍然存在 $0.3$ 的衰减率间隔。

## 2\. 本轮最重要的新增结果

从均匀完全占据的初态出发，定义角落格点的粒子数期望值为 $n_c(t)$，其中来自边界分支的贡献为 $n_c^{\mathrm b}(t)$。

我们严格证明了

$$
\boxed{
0\leq
\frac{n_c(t)-n_c^{\mathrm b}(t)}
{n_c^{\mathrm b}(t)}
\leq \frac{13}{21}e^{-3t/5}
}
$$

以及

$$
n_c^{\mathrm b}(t)\geq\frac34e^{-2t}.
$$

上述结论对所有允许的系统尺寸以及所有 $t\geq0$ 成立。

### 体模式相对于边界分支的贡献上界

体模式相对贡献低于 1% 的充分时间

# 6.876

适用范围

## 任意奇数 N ≥ 3

这个结论显著增强了原来的构造，因为它从一个没有空间局域性的物理初态出发，直接证明了边界分支对可测量局域粒子数的动力学主导作用。

此外，我们还给出了可以分别选择任意一个边界布居模式的初态，以及具有精确长时间角落密度分布的初态。

## 3\. 原创性核查

这次找到了三篇直接相关的核心文献：

| 文献 | 与本工作的关系 |
|--------|--------|
| Yang &amp; Bergholtz, PRResearch **7**, 023233 (2025) | 高阶趋肤模式的解析理论，在讨论部分提出完整主方程下的动力学筛选问题 |
| Yang et al., arXiv:2506.16308 | 一维 Lindblad 系统中的亚晶格耗散与边界模式动力学筛选 |
| Sarkar et al., Commun. Phys. **9**, 109 (2026) | 耗散 Hofstadter 晶格中的边缘选择性衰减，并预测两个开放方向下的长时间角落局域 |

其中第三篇尤其重要。它已经明确预测了二维开放边界下的动力学角落局域现象。\[[Anatomy of higher-order non-Hermitian skin and boundary modes](https://arxiv.org/html/2405.03750v3?); [Quantum dynamical signatures of non-Hermitian boundary modes](https://arxiv.org/abs/2506.16308?); [Chiral damping with persistent edge states from the interplay of topologies in open quantum systems](https://www.nature.com/articles/s42005-026-02573-z?)\]

我们的具体贡献是给出满足原题要求的显式二维 Lindblad 构造、完整解析衰减谱、角落模式数目的严格证明，以及系统尺寸一致的局域占据弛豫不等式。

目前的针对性文献调查没有发现与这组结果完全等价的既有证明。

## 4\. 数值验证

全部验证程序实际运行通过。

| 验证项目 | 结果 |
|--------|--------|
| 检验的晶格边长 | 3、5、9、17、33、65 |
| 最大晶格格点数 | 4,225 |
| 独立检查的完整费米子 Fock 空间维数 | 512 |
| 检验的二次观测量数目 | 81 |
| Lindblad 伴随演化恒等式最大残差 | $4.44\times10^{-16}$ |
| 直接密度矩阵演化最大残差 | $2.08\times10^{-17}$ |

## 5\. 完成度判断

按照我们之前调查的 Physics Commons 已接收成果的标准，我认为 **PC-2620 的科学内容和材料准备已经达到了合理的提交成熟度**。正式证明约16.7 KB，全文采用规范英文物理表述，包含完整模型定义、解析推导、物理观测量和相关文献定位。

目前仍有两项待完成的事项：官方注册的 Lean 任务文件由于访问限制尚未取得，因此没有官方 checker verdict；公开提交前还需要独立审阅和真实 AI 会话记录的整理。此次没有进行任何公开投稿。


## Follow-up on 2026-12-08 (redacted summary of actual run)

The contributor supplied the requested official task packages (message: “来了”). After reading the formal task, the assistant reported: “PC-2620 的 Lean 命题比原有结果更具体，要求所有 N≥2 成立、唯一最慢模式以及单点初态的密度渐近。” The subsequent mathematical construction uses two orbitals with a fixed vertical termination, horizontal drift entries 1/20 and 1/80, and local padded loss templates. See the main proof for the complete derivation. The actual independent verification run produced 11,318 passing finite-size checks (including 10,920 corner-tail checks), plus exact rational parameter assertions. The unmodified official checker returned `missing submission/Solution.lean`; no Lean environment was available. The tool outputs are preserved in the verification files.
