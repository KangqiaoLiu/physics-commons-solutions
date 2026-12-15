# Critical inverse-square energy of the two-sphere

The spherical upper and lower comparisons give the same finite part of a unit-density triangular lattice. The argument applies to all large point counts and keeps the ordered-pair and chord-distance conventions throughout. The lower comparison averages a planar Fourier inequality over every cap center, so it does not require microscopic crystallization of the optimizing points.

* [Mathematical proof](proof.md) and [notation](NOTATION.md).
* [Guide to the planar minorant and its exact certificates](SHARP_PLANAR_GUIDE.md).
* [Single Lean source](submission/Solution.lean). The target is `criticalRieszSecondOrderLimit`. All imports are named modules of the pinned Mathlib release. The full planar input is proved inside the source; the endpoint discharges the argument of `PC1132Rebuild.exactSphereLimit_of_real_tests` by `OAI.AtomicTriangular.sharp_gaussian_minorants`.
* [Verification and provenance](log.md), including the source digest and a guide to the redacted research record.
* [Apache 2.0 text](LICENSE) and upstream notices under `notices/`. Source revisions and adaptations are identified in the Lean file.

## Verification

The unmodified original verifier accepted the registered theorem at **L4, 1/1** in a local run using the verifier's supported 3,600 s first-check bound (not its default 1,800 s setting). The exact source and actual [checker output](check_output_extended.txt) are identified in the [verification log](log.md). The comparator took 3,157 seconds (52 min 37 s), exceeding the standard 1,800-second budget. No default-timeout pass was obtained. The JSON field `level: "A"` is the unmodified verifier output, not a scientific grade assigned by Physics Commons. This is a local replay result, not a posted submission or community decision.

The comparison uses Lean 4.35.0 with its matching Mathlib. In the original evaluation environment, point the supplied verifier at the `submission` directory. The standalone source does not require prebuilt local proof modules.
