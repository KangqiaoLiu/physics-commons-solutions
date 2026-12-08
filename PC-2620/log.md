# Research and verification record

## Analytical construction and numerical verification (7–8 December 2026)

The investigation used the exact diagonal similarity transformation of an asymmetric horizontal chain and the singular-vector decomposition of a vertically terminated Su–Schrieffer–Heeger chain with sublattice-dependent losses. The main construction employs fixed translated site and bond loss templates on every sample with $N\ge2$. The analytic proof establishes the complete drift eigenbasis, reciprocal marginal bounds, uniform corner localization, strict population-rate separation, and the positive long-time corner occupation in the full Lindblad evolution. The complete many-body Liouvillian spectrum is determined by the particle-number block structure. The complementary uniform-filling construction gives a size-independent relative bulk contribution bound and is documented separately.

The public problem statement, supplied official Lean specification and related literature were examined. The research and formalization conversations are indexed in `ai_trajectory.md`.

## Formal verification (8 December 2026)

Gemini (Neon) developed the Lean formalization in modules covering the sine basis, lattice coefficients, drift, vertical eigenbasis, diagonalization, localization, rate separation, and density trajectory. The modules were combined into a single file and compiled with Lean 4.35.0, followed by `leanchecker` and an axiom audit, as documented in the supplied local verification records. The redacted original compilation logs and fresh kernel and theorem-type checks are archived in `trace/lean_verification/`. The fresh checks returned exit code 0 and the axiom audit listed only `propext`, `Classical.choice` and `Quot.sound`. The recorded results and their provenance are described in `CHECKER_STATUS.md`.

The submission source was retained unchanged during the subsequent review. Source inspection against the official definitions and theorem statement, the static pre-screen, and an actual attempt to invoke the unmodified checker were performed. The checker reported that its required Lean environment was unavailable; its output is preserved in `trace/bobo_l4/previous_local_checker_output.txt`.

The four Python verification programs were independently executed on the final research directory. Their stdout is recorded in the corresponding output files. The numerical checks cover finite-size instances; the all-size result is established by the analytical proof and the supplied formal proof.

The independent run used Python 3.13.5, NumPy 2.3.5 and SciPy 1.17.0. The all-size model test passed 11,318 assertions across nine finite sizes from 2 to 64. The standard-library mirror test passed all five tested sizes, from 2 to 6. The companion tests checked the full-Fock adjoint identities, 81 traceless one-particle dyads, 36 two-particle wedge modes, and 64 eigenvalues of a finite Liouvillian. All four programs completed successfully.

## Official checker local re-verification (8 December 2026)

BoBo reproduced the server rejection in the pinned environment and corrected the imports and the qualified name of `Lattice.gauge`. The unchanged official checker then accepted the sole theorem with milestone L4 and score 1; the separate comparator also accepted the proof. The final source preserves the mathematical proof. The repair record, command outputs, and elaboration diagnostics are in `trace/bobo_l4/`. No official server recheck is claimed.
