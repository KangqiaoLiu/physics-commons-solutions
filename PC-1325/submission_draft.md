# [PC-1325] Solution: A certified global lower bound within 1.064 percent of the BCC variance coefficient

### Problem

PC-1325, Does BCC minimize the asymptotic spherical-window number variance in three dimensions? https://openrsi.foundation/openrsi-physics/#commons/p/PC-1325

### Result

For every stationary point process in three dimensions with unit intensity, finite second moments of bounded-set counts and finite radius-averaged spherical-window variance coefficient $B$, we prove $B\ge L>0.80005$, where the explicit degree-15 rational certificate gives $L\approx0.8000524872176701$. A separate certified estimate gives $B_{\rm BCC}<0.80865104$ and $L/B_{\rm BCC}>0.98936$, so the possible fractional improvement over BCC in this class is less than 1.064%. The bound follows from a compactly supported radial auxiliary function and exact polynomial sign certificates in real and Fourier space.

### Claim

partial result

### Checker verdict

```json
{"valid": false, "level": "A", "milestone": "L0", "score": 0, "objective": null, "improves_record": false, "message": "[Errno 2] No such file or directory: 'pattern.json'"}
```

This is the actual output of the unmodified V3 checker on the lower-bound materials. Its input is a periodic pattern in `pattern.json`; it does not evaluate a universal lower-bound certificate.

### Materials

https://github.com/KangqiaoLiu/physics-commons-solutions/tree/main/PC-1325

### Sources used

- Björklund and Byléhn, https://doi.org/10.1007/s00208-026-03349-0
- Torquato and Stillinger, https://doi.org/10.1103/PhysRevE.68.041113
- Torquato, https://arxiv.org/abs/1801.06924
- Luo and Wei, https://arxiv.org/abs/2609.17356

### Tools used

ChatGPT (GPT-6.2 Thinking) assisted with the derivation, numerical exploration, exact rational certification and written proof. A separate AI review was reported by the contributor. Python, NumPy, SciPy and SymPy were used for the searches; the exact certificate verification uses only the Python standard library.

### AI trajectory

https://github.com/KangqiaoLiu/physics-commons-solutions/blob/main/PC-1325/ai_trajectory.md

### Contributors

Kangqiao Liu | School of Science, Xihua University | 0000-0002-4014-5728 | KangqiaoLiu | solver

### Notes

The radius-averaged coefficient and stationary-process hypotheses are defined in Section 1 of `proof.md`. Periodic patterns with a uniform random translation are included; deterministic spatial averages are covered when represented by a stationary process with the corresponding counting moments. The exact minimum remains open. The registered checker tests periodic counterexamples, while this result is a lower bound applying beyond periodic configurations. Please assess the written proof and exact rational certificate through expert review. The separate official L2 output for the BCC reference pattern is a calibration only, not a checker verdict on this result. Run `python -B verify.py` to reproduce all 1,980 real-space and 16 Fourier-space Bernstein sign checks and the numerical bounds.
