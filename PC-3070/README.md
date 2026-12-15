# PC-3070: A thermodynamic variational formula for static W2

Full written answer to the affirmative alternative of [PC-3070](https://openrsi.foundation/openrsi-physics/#commons/p/PC-3070). On every finite connected weighted graph with strictly positive endpoint laws and freely controlled positive instantaneously reversible rates, the optimal second moment of the trajectory length equals the static squared Wasserstein distance. A cost combining the variance of that length with edge-resolved integrated entropy production and mobility has exactly the same infimum.

- [Complete proof](submission/proof.md): optimal transport dual scheduling, exact-marginal reversible implementation and moment control.
- [Research record](log.md): redacted work-log excerpt, not a full agent session export.
- [Diagnostics](verify.py) and [actual output](verify.log).
- [Checker scope](check_output.txt): no official checker run for the new written result.

Reproduce with Python 3 and NumPy/SciPy:

    python -m pip install numpy scipy
    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python -u verify.py

Primary source: [Vu and Saito, PRX 13, 011013 (2023)](https://doi.org/10.1103/PhysRevX.13.011013). The prior accepted negative results [#236](https://github.com/OpenRSI-Foundation/physics-commons/issues/236) and [#490](https://github.com/OpenRSI-Foundation/physics-commons/issues/490) concern different cost classes; the trajectory-level kinetic observable here is not time-local or determined by the unordered flux histogram.

Kangqiao Liu, Xihua University. AI-assisted research and independent proof review (GPT-6.3 Astra Max, ChatGPT Dot; GPT-6.2 assisted submission preparation). Request written scientific review.
