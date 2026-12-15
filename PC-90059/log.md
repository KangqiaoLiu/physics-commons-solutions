# PC-90059 work and verification log

All times are UTC on 15 December 2026. Development, exact arithmetic, and checker results are separate.

- 15:16:14: Development Lean 4.35.0 compiled the final theorem after verifying the 94-module dependency closure. A separate exact-integer readback verified 70 matrix and 11 column products.
- 15:16–15:18: Two independent AI reviewers checked the mathematical interfaces and the arithmetic of the integrated development submission.
- 15:42:21: The unmodified checker supplied with the problem began in the specified Lean 4.34.0-rc1 after two native runtime probes failed before verification. The exact Linux ARM64 runtime accepted the model file but rejected the initial proof text because of Lean-version differences in calculus tactics and finite-vector simplification. These errors were not bypassed by relaxing the checker.
- 16:30:11–16:30:35: The patched analytic prefix compiled on the pinned compiler. A separate patch made finite coordinate identities explicit. The proof goal, model, finite certificates and claim were unchanged.
- 16:32:48: A fresh run of the supplied checker began on the combined candidate in a network-disabled Linux ARM64 container. The exact-integer readback was also repeated on those bytes; see `review/EXACT_ARITHMETIC.txt`.

For an independent replay, use the pinned task linked from the README and run:

```sh
python3 verifier/check.py /absolute/path/to/this/package/submission
```

The pinned compiler is Lean 4.34.0-rc1 (commit 3447a668783dbce1a8fdb97101dd067687b2b418), with Mathlib revision de5ce8a9a66a4aa68a9bdbb35b63a06d34d9ca11. The verifier's original task files are obtained from the linked release.

The following attempts concern the original verification environment. They did not change the model, hypotheses, orbit construction, numerical data, or theorem statement.

- 15:42:21. The first run of the proposer-supplied checker started in the pinned Linux ARM64 toolchain. It accepted the model file. The proof written under Lean 4.35 used calculus and literal-vector tactics that the pinned 4.34 elaborator handled differently, and Solution was rejected.
- 16:30:11–16:30:35. The author replaced parameter-smoothness machinery at fixed feedback by the smoothness of the operator exponential, and dropped the two unused pilot sections. The affected analytic prefix compiled with the pinned compiler.
- 16:32:48. The independent portability patch replaced implicit finite-coordinate reductions with explicit elementary equalities. The exact arithmetic on the new bytes succeeded; the pinned checker still hit its 4096 MiB compiler limit.
- 16:35:33. Splitting the matrix multiplications into separate row certificates did not remove the memory failure. This variant was not kept.
- 16:37:19. The same auxiliary proof statements and complete proof bodies were declared as opaque constants so they elaborated synchronously on the pinned compiler. This finished the Solution stage within the original memory limit, exposing two remaining calculus tactic mismatches in the chord bound. A separate Python 3.12 exact-integer replay confirmed the full set of arithmetic checks on this version.
- 16:40:50. The two remaining derivatives were handled by explicit scalar identities instead of tactic-generated equalities between linear-space instances. The same checker was invoked again, offline, with the original compiler, dependencies, math model, and budgets.

The human selected the problem scope, directed the independent reviews, and requested the exact proof, reproducible verification and de-identification. AI assistants carried out the analytic and formal proofs, independent mechanical and numerical checks, and toolchain compatibility work. The initial development and the later original-checker attempts are distinguishable in the dated records. The full private conversations and arbitrary early machine state are not part of this record.


Final pinned local replay: 2026-12-15T16:40:50Z to 2026-12-15T16:44:26Z; source SHA-256 `c07876359ccfa4ac636d4afd1e53991aab3d374ae8c9a25ef4a98e5e27782bf7`. Definitions, Solution, wrapper Audit and kernel replay all exited zero. The reported axiom list is `Classical.choice, Quot.sound, propext`. The JSON preserves result fields and compiler diagnostics; temporary file paths were redacted.
