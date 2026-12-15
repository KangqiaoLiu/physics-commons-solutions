# PC-90059: redacted development record

The human requested an exact answer to the deposited question, an independently checked proof including its actual formal source, and backups after a prior loss of working files. This record starts with the recoverable current development run. Earlier unrecorded work and the complete original chat and tool transcript are not available here. This is an account of actions, artifacts and observed outcomes, not a reconstructed transcript. Dates in this section are 2026-12-15 UTC. The accompanying module records preserve exact observed start times, available end times, commands, output, exit codes and hashes. An omitted end time means that the log did not record it.

## Restoration and first route

13:23:52–13:26:55. Rebuilt the unmodified definitions and sixteen restored modules on the available 4.35 development compiler. The earlier zero-feedback orbit solved only the isolated guard problem. It did not establish attraction of a coupled nonlinear orbit.

13:26:55–13:29:45. The author branch constructed a moving guard chart, propagated first variations through four impacts, and used signed-area decay plus a phase anchor to eliminate the transverse and tangent kernels of the relative shooting derivative. The local implicit-function argument then gave positive feedback, still at zero angle scale. Logs preserve the failed derivative and kernel elaborations and the later corrections. This route did not supply the multiplier bound. Its pilot-specific modules are excluded from the final dependency closure when not needed.

## Two-flight positive-feedback route

A separate stability branch found a shorter orbit certificate: a push by clock 0 followed by free propagation to the next downward crossing of clock 3, with a sign reversal and relabeling. This fixes the feedback before the nonlinear continuation. Exploratory numerical propagation located candidate parameters. A directed-integer interval check independently supported a shooting bracket, the guard geometry and a contractive 256th power. The Lean route uses different enclosures, including an analytic energy bound; the interval program is not a proof oracle.

13:33–13:48. The author branch constructed differentiable fixed-mode paths by pulling back the nonlinear residual along the linear group, then proved genuine switch legality and uniqueness against arbitrary compatible forward trajectories. Development failures included wrong application types in the path superposition and fixed-mode charts, a continuity tactic that did not resolve the denominator, and mismatched boundary hypotheses in the reset argument. The successful source uses explicit local hypotheses at guards.

13:49–14:17. The author branch assembled infinite paths by concatenation, used the signed permutation to prove primitive period, operating excursions and distinct histories, and connected arbitrary initial phase to all-time orbital estimates. The stability branch supplied the moving-hit derivative, a stable iterate criterion, the positive-amplitude branch and entry from either flight. At 14:17:37, the integrated module AffineMotion compiled with only the standard three axioms. It still required a *finite* affine certificate. The dependency row is not an unconditional proof.

## Arithmetic verification

The author branch reduced the two exponential estimates to scaled Horner evaluations and dyadic squaring. Packed integer rows implement an exact residual test; symmetry reduces the equivariant row checks, but the nonsymmetric shooting and return maps use full matrices. A common approximate inverse controls the closure solution across the shooting bracket, allowing the exact phase condition to be imposed by the intermediate value theorem. An independent integer readback checked the actual emitted row literals.

14:16–14:29. A single low-memory compile aborted during imports (Pack16, attempt 2, exit 134); normal serial compilation succeeded. An exponential composition proof using the wrong scalar normed-algebra instance was replaced by the real-series convergence-ball identity. The stability branch proved a decreasing quadratic energy bound for second derivatives, used chord bounds between endpoints to certify all intermediate signs, and generated the two rank-one hit corrections and eight return-map squarings. The integrated tree checked the individual powers through Power256. Independent integer readback gave the final nominal row sum below 1/4 and a propagated error radius below 1/250. Two initial attempts at the Horner endpoint hit the elaborator recursion limit. Attempts 1 and 2 at the preconditioner residual had a mismatch in simplifying a negative scalar multiplication. These failures are recorded separately from subsequent attempts.

14:32:26–14:32:40. The imported final stability steps HitTests, MovingFields, PowerBridge and PowerFinal compiled into the shared working tree. In parallel preparation the Horner proof exposed a depth problem when the elaborator compared a fixed-degree unfolded Taylor polynomial. The pending proof abstracts the degree before specializing to 15. A sign conversion in the shifted linear system also blocked elaboration; the integer residual was reoriented to use the sum of two positive terms with subtraction at the end. The Python readback verifies its magnitude.

14:33–14:46. The next serial build was queued and the computer disconnected while another compilation held the lock. There is no exit code for this queued job. Source files and logs were recovered from persistent storage but temporary object files were lost. A new compilation of the same Definitions source completed after the restart. The dependency helper cone.py computes the minimal import order for the remaining proof, and the batch script now rechecks a source with missing objects in persistent storage even when its prior success is recorded. The earlier script is retained as batch01.

14:48:34–14:52:22. The initial restored import cone rebuilt through HalfStepModes, with the next file interrupted by the serial lease limit. The succeeding lease completed the missing dependencies and the corrected Shots16. At its cutoff, the first attempt at the symbolic-degree Horner proof was incomplete.

14:53:20–14:55:44. The unchanged symbolic-degree Horner proof compiled in attempt 6. Interval16 and Root16 both passed at first execution, certifying the entire interval and an exact root conditional on the two nominal exponentials. The first Seeds16 proof failed because casting simplified the power into a numeral on one side of a proposed reflexivity proof. Normalizing both sides repaired it. Both sets of fifteen Horner products and twelve squarings compiled by 14:54:32. The second Seeds16 attempt then passed at 14:55:44. A separate run of python certificate/check_power.py at 14:55:53 rechecked the emitted integer arithmetic successfully. The exact arithmetic is part of the proof rather than an external oracle.

## Integration and independent arithmetic check

14:55:37–14:56:50. The restored build completed the dyadic stability and energy-based sign modules. Their earlier successful log records remained available after the machine restart; the later runs rebuilt their object files. The final integration request queued at 14:58:51. It required additional object files for already verified modules, then Join16.

15:00:52. A separate exact arithmetic script read the in-memory assembled source, SHA-256 25145dd5f2bbff6cc0f1d2a576f4d1976fc759a6baa5b47f52be377907bd778d. The script used integer and rational arithmetic to verify the physical generator, signed permutations, 70 matrix and 11 vector products, interval signs, energy estimates, and derivative power errors. The same data give a nominal norm below 0.23 and an error below 0.000499. That check did not elaborate Lean. The file review/PROOF.md describes how the continuous estimates and these finite inequalities combine.

15:07:21. On a reviewer suggestion, the written proof now makes the factor 2/3 in the second-order remainder bound explicit; the independent readback includes an exact check of the resulting constant. This clarification required no change to the Lean source.

15:14:06–15:16:14. The integrated remaining imports ran in two serial batches. The first reached its 85-second wall limit at 15:15:31 and the second resumed on missing objects. Join16 compiled at its first attempt. Candidate.solution has type Metronome.NewClusterMotion and the module audit printed only propext, Classical.choice and Quot.sound.

15:16:18–15:16:19. The author assembled the dependency closure of 94 modules. The physical files submission/Solution.lean (844485 bytes) and submission/claim.json (27 bytes) were created. The source hash matches the preview above. The claim hash is ea3be6da7ebb1a586eed3956075d6835ed8902e2353a43e8a56a2fe8e03a7ad1. Commands "python assemble.py" in the working source directory and "python freeze.py" in the project directory are recorded in assembly-01.log and review-final-01.log. The latter rechecked every module hash, entry name, exact file assembly and the integer inequalities on the frozen source. The pair was then sent to the two rotating reviewers for final validation.

## Evidence conventions

The author and stability branches are AI assistants working under human direction. The module log is the author's integrated build, including imported contributions retested in that tree. Diagnostics for failed attempts are retained to show the transition between versions; they are not accepted proof terms. The three development checks are distinct: compiling modules, compiling a standalone source followed by declaration replay, and running the pinned official verifier. Only the corresponding observed logs can certify each stage. The raw project location and machine-specific paths are removed from the redacted records, and the official definitions and checker are not redistributed.

## Compatibility and pinned replay

The following attempts concern the original verification environment. They did not change the model, hypotheses, orbit construction, numerical data, or theorem statement.

- 15:42:21. The first run of the proposer-supplied checker started in the pinned Linux ARM64 toolchain. It accepted the model file. The proof written under Lean 4.35 used calculus and literal-vector tactics that the pinned 4.34 elaborator handled differently, and Solution was rejected.
- 16:30:11–16:30:35. The author replaced parameter-smoothness machinery at fixed feedback by the smoothness of the operator exponential, and dropped the two unused pilot sections. The affected analytic prefix compiled with the pinned compiler.
- 16:32:48. The independent portability patch replaced implicit finite-coordinate reductions with explicit elementary equalities. The exact arithmetic on the new bytes succeeded; the pinned checker still hit its 4096 MiB compiler limit.
- 16:35:33. Splitting the matrix multiplications into separate row certificates did not remove the memory failure. This variant was not kept.
- 16:37:19. The same auxiliary proof statements and complete proof bodies were declared as opaque constants so they elaborated synchronously on the pinned compiler. This finished the Solution stage within the original memory limit, exposing two remaining calculus tactic mismatches in the chord bound. A separate Python 3.12 exact-integer replay confirmed the full set of arithmetic checks on this version.
- 16:40:50. The two remaining derivatives were handled by explicit scalar identities instead of tactic-generated equalities between linear-space instances. The same checker was invoked again, offline, with the original compiler, dependencies, math model, and budgets.

The human selected the problem scope, directed the independent reviews, and requested the exact proof, reproducible verification and de-identification. AI assistants carried out the analytic and formal proofs, independent mechanical and numerical checks, and toolchain compatibility work. The initial development and the later original-checker attempts are distinguishable in the dated records. The full private conversations and arbitrary early machine state are not part of this record.


2026-12-15T16:40:50Z to 2026-12-15T16:44:26Z. Unmodified verifier accepted the exact submitted proof with `valid: true`.
