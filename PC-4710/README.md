# PC-4710: Interacting point-gap topology of exceptional insulators

For a three-dimensional, number-conserving fermion system, the winding under three boundary twists survives an interacting deformation that preserves the many-body point gap. It equals the initial Bloch winding in an explicit finite-density interacting family. The gap condition does not, however, make physical stacking an operation on the class of a single layer: two gapped representatives connected at one copy have double-stack windings of $8V$ and zero, respectively, at the same filling and additive reference. Both endpoints are gapped under all common twists.

A surviving winding has a surface signature in a half-infinite cylinder. Two local terminations of the same interacting bulk give, respectively, a localized adjoint eigenbundle with Chern number $n$ and a localized right eigenbundle with Chern number $-n$. The open disk is clear of approximate bulk states escaping in depth, and the surface result persists under the small finite-range perturbations specified in the proof. The construction uses a finite transverse section, and its localization and gap estimates are uniform in its size.

- [Solution and conventions](submission/proof.md)
- [Twist winding and the physical stacking comparison](submission/stacking.md)
- [The common periodic gap in all charge sectors](submission/all_charges.md)
- [Interacting surface theorem](submission/surface.md)
- [Research trajectory](trace/AI_TRAJECTORY.md), [work log](log.md), and [local replay](diagnostics.txt)

The [official entry](https://openrsi.foundation/openrsi-physics/#commons/p/PC-4710) designates expert review and has no checking program. The proofs are analytical. Run `sh reproduce.sh` with Python, NumPy and SciPy to reproduce the finite-size and exact arithmetic checks. These checks corroborate particular steps; the infinite-volume conclusions use the analytical estimates.

Text and data: CC BY 4.0. Code: Apache-2.0.
