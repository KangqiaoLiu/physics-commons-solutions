# Research record, 7 December 2026

1. Re-read the public statement of PC-1325. Compared the previous fixed-cell search with the remaining conjectures and selected PC-1325 for joint cell and basis optimization.
2. Derived and implemented the five independent cell-shape derivatives and the basis-position derivatives for the periodic Ewald sum. A finite-difference comparison on a three-point configuration gave a maximum discrepancy of 6.04e-10. Ran `search.py` for 28 starts with 1, 2, 3, 4, 6, 8, 12, and 16 points per cell, and evaluated each output at two larger Ewald cutoffs. No credible value below the BCC reference was found. The complete recorded results are in `results.json` and `search_output.txt`.
3. Derived the variance lower-bound principle from the positive covariance spectral measure and the nonnegative off-diagonal part of the real-space pair measure. Constructed compactly supported radial test functions from sums of independent uniform sphere vectors, whose Fourier transforms are polynomials in the squared sinc function multiplied by the biharmonic Green function multiplier.
4. Used the projection onto one coordinate to derive piecewise polynomial expressions for the radial expectation in the test function. Ran linear programs imposing nonnegative Bernstein coefficients in real and Fourier space for polynomial degrees 2 through 12. Reconstructed the selected degree-12 coefficients as exact rationals by solving the active linear constraints. Used scale 1493/5000 near the maximizer of the resulting explicit bound.
5. Implemented an independent exact rational verifier, using a rational pi enclosure and elementary series and geometric tail bounds for the BCC comparison. `python verify.py` passed all assertions. The output includes 13 Fourier and 324 real-space Bernstein coefficient checks and the certified constants.
6. Consulted the four references listed in `proof.md`, including the spectral formulation in Björklund and Byléhn and the recent Bravais-lattice minimization result of Luo and Wei. The official periodic-counterexample checker was not run, since the result is a different kind of contribution and the full task package was not available. No submission was posted. The full agent session export is separate from this research record.


## Second scientific review (2026-12-07)

The original degree-12 certificate was checked before refinement. Numerical optimization with subdivided real-space polynomial constraints yielded a degree-15 candidate; exact active-constraint reconstruction and rational scale selection produced the supplied certificate. The continuum inequalities are verified with rational arithmetic, not a sampling grid. Higher-degree searches were not uniformly successful; no claim of optimality of this dual bound is made.

The public registry generated 2026-12-04 was inspected. No files were uploaded, no issue was opened, and no official checker was run. The present record distinguishes analytical proofs from computational diagnostics.


## 2026-12-08 submission-format review

The public registry and official contribution instructions were rechecked. `CHECKER_STATUS.md` records the outcome. No registered checker was run for this review; the scientific proof and existing research verification outputs were retained unchanged. No public submission or repository update was performed.

## 2026-12-08: official checker inspection

The contributor supplied the official PC-1325 task. Its unmodified checker requires a periodic point pattern in `pattern.json`; it does not accept universal lower-bound certificates. A local run on the research directory returned the missing-pattern verdict in `check_output.txt`. Separately ran the unmodified checker on the standard BCC reference: L2, `improves_record: false`, with the certified interval in `official_bcc_baseline_output.txt`. Reran `python -B verify.py` and obtained the same exact rational verification output as the original research package. No scientific files or coefficients changed. No public actions performed.

## Final reproduction (2026-12-08)

The contributor supplied the final archive after a separate AI review. The supplied archive contains the same proof, certificate and verification materials as the preceding official-scope version. On 2026-12-08 the exact rational verifier was rerun; all 1,996 sign checks and bound assertions passed. The separate reviewer’s full session export was not supplied; no transcript of that review is reconstructed. The commands and actual output appear in `final_reproduction.txt`.
