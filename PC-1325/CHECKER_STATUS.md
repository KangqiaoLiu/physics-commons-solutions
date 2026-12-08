# Official checker status

- Registered type: V3, certified numerical comparison of periodic patterns.
- Input: `submission/pattern.json`, with exactly `cell`, `grid`, and `sites`. The checker certifies a reciprocal-space variance coefficient and compares its upper endpoint with the certified lower bound on the BCC record.
- Scope: a periodic counterexample to BCC minimality, with an integer period basis and between one and 32 rational fractional sites, at unit number density.
- Contribution: a universal lower bound on the radius-averaged coefficient for the stated stationary-process class, certified independently by exact rational polynomial sign checks. This is not a periodic counterexample and is not a new upper-bound record.

The contributor-supplied official task package and unmodified checker were inspected and executed on 2026-12-08. `check_output.txt` records the actual local result on the lower-bound research directory: `valid: false`, L0, because `pattern.json` is absent. The checker does not evaluate the lower-bound certificate. No official passing verdict is claimed for the contribution.

Separately, running the unmodified checker on the conventional BCC reference pattern returns L2, with `improves_record: false`. This is a calibration of the official checker and a comparison of the coefficient normalization, not verification of a new result. Its actual output is stored in `official_bcc_baseline_output.txt`. The certified interval is approximately [0.80865102757187872804, 0.80865102757187872856], consistent with the independent BCC upper enclosure in the proof. The more precise endpoints are in the JSON output.

The independent exact verification of all 1,980 real-space and 16 Fourier-space Bernstein coefficients and the lower bound was repeated; its output is `verification_output.txt`. The proof and original certificate are unchanged. A reproduction does not require the official checker.

The appropriate assessment of this contribution is expert review of the proof and exact lower-bound certificate. Submitting a reference BCC `pattern.json` would not verify the claimed lower bound and would misidentify the contribution. The checker is therefore not supplied with an unrelated pattern. No changes to the official checker or record are necessary. Gated official task files are not included or redistributed.
