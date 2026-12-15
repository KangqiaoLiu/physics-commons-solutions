# PC-385: Optimal symmetric error exponent of adaptive quantum illumination

Full written solution of [PC-385](https://openrsi.foundation/openrsi-physics/#commons/p/PC-385). For the thermal replacer and thermal attenuator in the problem, the exact adaptive symmetric error exponent is the optimized forward one-use relative entropy:
\[
 F(N)=\eta N\log(1+1/B)-\int_0^1\log\!\left(1-\frac{\eta Nt}{(B+t)(N+1-t)}\right)dt .
\]
The upper bound \(-N\log(1-\eta/(B+1))\) for arbitrary parallel strategies is strictly smaller throughout \(B>0,N>0,0<\eta<1\). The fixed-length protocol satisfies the unconditional mean photon budget separately at every channel use under both hypotheses.

- [Complete proof](submission/proof.md).
- [Research record](log.md): redacted work-log excerpt, not a full agent session export.
- [Diagnostics](verify.py) and [actual output](verify.log).
- [Checker scope](check_output.txt): no official checker run for the new theorem.

Reproduce with Python 3:

    python -m pip install numpy scipy mpmath sympy
    python -u verify.py

Main references: [De Palma and Borregaard](https://arxiv.org/abs/1802.02158), [Wilde et al.](https://arxiv.org/abs/1808.01498), [Nair and Gu](https://arxiv.org/abs/2002.12252). The previous accepted [issue #152](https://github.com/OpenRSI-Foundation/physics-commons/issues/152) proves strict separation at one parameter point. The present result determines the exact adaptive exponent across the full parameter range, not the exact parallel exponent. No claim is made for a conditional per-record energy bound.

Kangqiao Liu, Xihua University. AI-assisted research and independent proof review (GPT-6.3 Astra Max, ChatGPT Dot; GPT-6.2 assisted submission preparation). Request written scientific review.
