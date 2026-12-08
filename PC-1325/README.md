# A global lower bound for PC-1325

For a stationary point process of unit intensity in three dimensions with finite second moments of local counts and finite radius-averaged spherical-window variance coefficient, we prove a lower bound strictly greater than 0.80005. We also certify that the body-centered cubic lattice has coefficient below 0.80865104. The universal lower bound exceeds 98.936% of the BCC coefficient.

The theorem uses a compactly supported radial function, a Fourier inequality, and exact polynomial sign certificates on a subdivided interval partition. The proof is in `proof.md`. All statements about the continuum sign conditions and the numerical constants can be checked using only the Python standard library:

```sh
python verify.py
```

The script uses the rational polynomial coefficients in `certificate.json` and regenerates `verification.json`. The accompanying `verification_output.txt` records the result of the actual execution. The separate numerical exploration in `search.py`, `dual_search.py`, and `higher_degree_search.py` can be reproduced with the packages in `requirements.txt`; the proof and exact verifier do not depend on the numerical optimization software.

The result is a partial solution to [PC-1325](https://openrsi.foundation/openrsi-physics/#commons/p/PC-1325). The exact global minimum remains open. The present result is a universal lower bound for the stated stationary-process class. The registered V3 checker accepts periodic-pattern certificates for upper-bound improvements, not the lower-bound certificate. See `CHECKER_STATUS.md` for its actual scope and the locally reproduced results.


## Refined degree-15 certificate

The supplied degree-15 rational certificate proves a lower enclosure of approximately $0.8000524872176701$ and a BCC upper enclosure of approximately $0.8086510306001764$. Their ratio exceeds $0.98936$, limiting the possible fractional reduction relative to BCC to less than $0.01064$ in the stated stationary-process class. All 1,980 real-space and 16 Fourier-space Bernstein coefficients satisfy the exact sign constraints. `refined_search.py` is an optional numerical discovery script for a nearby scale; the shipped exact rational certificate at $a=17013/50000$ is the object verified by `verify.py`.

Run `python -B verify.py` to reproduce the associated checks; the recorded output is in `verification_output.txt`. The redacted prior conversation excerpts are in `ai_trajectory.md` and the present audit is documented in `log.md`.

## Official verification

See [CHECKER_STATUS.md](CHECKER_STATUS.md) for the registered checker status, scope of the contribution and independent reproduction outputs.

The official checker was independently calibrated on the reference BCC construction, giving L2 and no record improvement. The exact BCC interval is recorded in `official_bcc_baseline_output.txt`. This is not a checker pass for the lower-bound result.
