# PC-1132: sharp Gaussian minorants, redacted research record

All times below are UTC on 2026-12-15. They refer to recorded computation
events in this recovery, not to the time of discovery of the underlying
theorem. Earlier work that was unavailable for replay is not counted as
verified. This branch has no complete earlier transcript. The retained
evidence is the source, the recorded diagnostics and the matching compiler
receipts. This is a methods and results record, not a verbatim chat.

## Scope and sources

The researcher requested continuation on the exact original target,
independent checking, and recoverable backups. The supplementary AI
contributor worked on the sharp planar Gaussian auxiliary functions; a
separate contributor developed the reduction from the sphere and its
arithmetic. The public mathematical construction and substantial parts of
the Lean source come from [OpenAI's triangular-lattice development](https://github.com/openai/math/tree/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/Triangular),
under Apache-2.0. Rebuilding this construction in compact form is a
formalization contribution. The Gaussian theorem itself is prior work.

The target of this component, for each positive Gaussian parameter, is a
real radial Schwartz minorant with nonnegative real Fourier transform,
matching the Gaussian at all nonzero triangular-lattice points and with
Fourier transform zero at every nonzero dual point. The signature of
`sharp_gaussian_minorants` is checked against the pinned source. We keep the
normalization of the Fourier transform, the lattice and its dual fixed.

## Reconstruction and validation

- 13:32:01–13:32:08. The pinned basic definitions and interval calculation
  primitives compiled under Lean 4.35.0. Keeping the full upstream tables
  would exceed the size restriction on a single solution. Instead of
  importing that theorem or accepting numerical outputs as facts, we
  reconstructed the polynomial and Fourier data, propagated directed
  intervals and proved the comparisons by kernel reduction.
- 13:34:52–13:41:57. We adapted the Bernstein positivity test to multiply
  by a nonnegative integer weight and divide with outward rounding. An
  initial proof tried to unfold an old tabulated row after its replacement
  by a variable; deleting this invalid unfold fixed the proof. The 14
  sign files cover 567 ordinary and 92 exceptional comparisons. These
  comparisons concern integer grids; identifying the grids with the actual
  analytic data is a separate obligation.
- 13:38–13:53:34. We used signed Kronecker substitution to group each
  21-by-8 matrix of sums with 124 complex products per entry. A separate
  proof bounds every signed digit before extraction, ruling out carries.
  Early attempts failed on finite-sum rearrangement and a reduction time
  limit. The calculation was decomposed into exact evaluation, signed
  extraction, input bounds and row certificates. We corrected a Lean
  syntax conflict and a normalization mismatch in the real error bound.
  Fourteen row certificates and the bounds transferring these computations
  to the complex analytic quantities then compiled.
- 13:48:15–14:14:33. A polynomial build exhausted an initial 35-second
  wall allowance and was subsequently rebuilt. Missing Fourier-column
  identities and sine and pi estimates required explicit dependencies.
  The four spectrum tables passed by 14:11:24. At 14:14:33 the resulting
  sign lemmas still required the finite coefficient table membership;
  that check was explicitly left open until the matrix proof.
- 14:10:22–14:19:31. Certified half-step exponential intervals followed by
  integer powers supply the required radial samples. A proof of the nodes
  initially failed to unfold the residue table; explicit reduction repaired
  it. Curvature bounds and the analytic kernel estimates passed. The
  integer sanity checks are independent of the Lean checks and do not
  substitute for them.
- 14:20:15–14:26:59. The first ten physical matrix rows compiled directly.
  A redundant queued job was cancelled before compilation; its nonzero
  scheduling receipt does not certify anything. The sine barrier on the
  complement uses an adaptive rational partition. Candidate endpoints were
  proposed numerically, but coverage and all inequalities were checked on
  closed intervals in Lean. The far-field lower bound passed at 14:26:59.

- 14:29:18–14:35:00. An alternative packed product computes all 460
  entries of the 20-by-23 physical matrix. The proof controls the error
  from using the lower endpoints before the signed integer computation.
  Its first build left a numerical equality unsolved in a `convert` step;
  applying the arithmetic tactic to both goals closed it. The entire packed
  proof compiled at 14:33:40 in 48.483 seconds. All four direct checks
  of five rows each also passed, the last at 14:34:41. The assembled
  witness uses only the packed version. The seven sets of remainder tests
  and their join finished at 14:35:00.

- 14:40:20–14:40:22. An independent Python check read the scaled integer
  arrays from the candidate source. It verified all 40 residual column
  bounds for the two inverse approximations, 320 entries on the right-hand
  sides, 320 entries after applying the inverses, and all 368 final
  coefficient intervals. The worst residual column sum was below
  1.166 × 10⁻²⁷, compared with the bound 10⁻²⁶. We repeated the same
  check on the assembled component. This test checks the numbers; the Lean
  proof establishes their relation to the analytic functions.


- The execution session disconnected while waiting for the shared
  build lock. At 14:45:52 the proof sources and earlier receipts were still
  present, but temporary compiled dependencies were gone. We therefore
  regenerated the required Lean objects from their recorded sources in a
  persistent build directory, starting at 14:46:23. The earlier 99
  component successes are retained in the history, not counted as
  additional proof obligations.

- 14:58:42–14:58:49. The first parameter check reported missing lemmas
  on exponential and pi bounds and the lattice scale. Adding explicit
  imports left the numerical estimates unchanged. The revised parameter
  proof passed at 15:15:43 after the shared compiler became available.

- 14:56:50–14:58:39. The inverse and coefficient
  proofs established interval membership for the actual two matrices.
  At 15:32:10 the sign arguments were recompiled using that
  theorem, with no coefficient membership assumption.
- 15:15:35–15:33:18. We checked the
  admissible parameter region, the finite and infinite correction, and the
  Taylor and remainder bounds. The sign proof covers the full real radial
  variable. Fourier reciprocity extends the construction from rates at
  least one to all positive rates. The final theorem printed exactly the
  three standard dependencies `propext`, `Classical.choice`, and
  `Quot.sound`. All 111 transitive source modules have matching
  successful Lean receipts in dependency order. The final signature was
  compared with the pinned public theorem.


## Reproduction

The modular command, with paths shortened for redaction, was
`lean -j2 -R src -o <build>/<module>.olean src/<module>.lean` against
the pinned Mathlib environment. Compilation order, source hashes, recorded
elapsed times and available UTC stamps are indexed separately. Packaging
removes per-module imports and diagnostic print commands, wraps each body
in a section, and inserts whitespace at a few operators that acquire a
different lexical interpretation under the full Mathlib import. The
packaged source must be checked again as a single file. A verified
component alone is not a result from the official checker.
