# AI trajectory: PC-7037

Selected verbatim excerpts from the conversation of 2026-12-08, together with the recorded verification commands and outputs from the final review. The available excerpts are not a complete session export. The full raw conversation and tool-call stream are not available as a file in this environment. The scientific proof is provided separately in `proof.md`.

## User instruction

> 可以，我们专心来搞7037。你需要自己再来一轮吗？Neon那边还在跑Lean哈哈哈哈哈哈，她脑子都要烧坏了

## Assistant progress update

> 复核到目前为止，核心构造没有发现矛盾。我把上一版最依赖几何直觉的割集论证改成了逐行计数：只要割集短于半个周长，就必然存在未被切断的轴向行；再利用连通性即可严格控制割集包围区域的直径。这样可以省掉原先关于双对偶路径是否绕圆柱的讨论。

## User instruction

> 每个题目中用到的表述全部保证使用各自领域内的广泛接受并使用的规范表述，或物理学规范朴素表述。这里面禁止使用任何你的自创术语、黑话等。保证人类和其他第一次看到这些材料的AI可以在不猜测任何内容的情况下，百分百理解，不产生歧义或者任何可读性问题。不要使用任何超短句、电报体，不要使用任何防御性表述，不要使用任何二元对立写法，不要提及任何其他读者本不用看到的内容，比如我们内部淘汰过的东西。我们提供反例，最好能提供physical intuition。
>
> 以上这些是我们一直强调的一些细节，你别忘记了哈，我再提醒一下。

## User request

> 可以开始准备7037 wrapup了

## Assistant progress update

> 正式 Lean 定义和现有证明逐项对照后，构造覆盖了全部假设。我会把最终稿写成自洽的反例定理，先定义几何、张量和局域性条件，再证明聚类和边界非局域性；相关文献放在物理解释中。自动 checker 仍只检验正向定理，我会保留实际返回值，并准备书面审核请求。

## Verification tool calls and outputs

The following commands were executed during the final review, with local directory names omitted:

```sh
python -B verify_boundary_ising.py > verification_output.txt
python -B verify_independent.py > independent_output.txt
```

The complete captured outputs follow.

```text
{'L': 3, 'separation': 1, 'correlation': '1.0000000000000000000000000000000', 'one_minus_correlation': '1.0000000000029999999999960000000E-58', 'mixed_difference_ratio': '1.9999999999999999999999960000000', 'strict_ratio_gt_1_99': True}
{'L': 4, 'separation': 2, 'correlation': '1.0000000000000000000000000000000', 'one_minus_correlation': '1.0000000000040000000000010000000E-58', 'mixed_difference_ratio': '1.9999999999999999999999960000000', 'strict_ratio_gt_1_99': True}
{'L': 5, 'separation': 2, 'correlation': '1.0000000000000000000000000000000', 'one_minus_correlation': '1.0000000000040000000000020000000E-58', 'mixed_difference_ratio': '1.9999999999999999999999960000000', 'strict_ratio_gt_1_99': True}
{'L': 6, 'separation': 3, 'correlation': '1.0000000000000000000000000000000', 'one_minus_correlation': '1.0000000000040000000000030000000E-58', 'mixed_difference_ratio': '1.9999999999999999999999960000000', 'strict_ratio_gt_1_99': True}
{'L': 7, 'separation': 3, 'correlation': '1.0000000000000000000000000000000', 'one_minus_correlation': '1.0000000000040000000000030000000E-58', 'mixed_difference_ratio': '1.9999999999999999999999960000000', 'strict_ratio_gt_1_99': True}
All exact arithmetic assertions passed.
```

```text
Independent direct tensor contraction: all 512 spin configurations; exact ratio > 1.99; agrees with transfer calculation.
Exhaustive bonds L=3, m=3, wired=False: 89 bonds, 0 short cuts
Exhaustive bonds L=3, m=3, wired=True: 141 bonds, 0 short cuts
Exhaustive bonds L=3, m=6, wired=False: 2882 bonds, 0 short cuts
Exhaustive bonds L=3, m=6, wired=True: 4338 bonds, 0 short cuts
Exhaustive bonds L=4, m=4, wired=False: 3111 bonds, 0 short cuts
Exhaustive bonds L=4, m=4, wired=True: 5640 bonds, 0 short cuts
Connected sets of size <=3, L=7, m=7, wired=False: 392 bonds, 14 short cuts
Connected sets of size <=3, L=7, m=7, wired=True: 392 bonds, 7 short cuts
Connected sets of size <=3, L=10, m=20, wired=False: 1730 bonds, 220 short cuts
Connected sets of size <=3, L=10, m=20, wired=True: 1730 bonds, 210 short cuts
Connected sets of size <=3, L=16, m=32, wired=False: 4496 bonds, 1712 short cuts
Connected sets of size <=3, L=16, m=32, wired=True: 4496 bonds, 1616 short cuts
Uniform constants: disconnection upper bound 0.000512000000262; mu=1.33704353068, C=724955350.399
All independent checks passed.
```

The official checker was also executed on the final directory. Its output was:

```json
{"valid": false, "level": null, "milestone": null, "score": null, "message": "missing PC-7037/Solution.lean"}
```
