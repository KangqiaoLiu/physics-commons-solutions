# PC-277: Fourier optimality and rigidity for arbitrary POVMs

For every local dimension $d\ge 3$, the prescribed maximally entangled pair has the same optimal CGLMP value over arbitrary $d$-outcome POVMs as it does under the standard Fourier measurements. Equality determines all four labeled measurements up to one unitary on Alice and its complex conjugate on Bob, in the Schmidt basis.

The proof attaches Fourier phases to the square roots of the effects. This preserves the outcome correlations while producing operators whose support can depend on the Fourier mode. The resulting score bound accounts for the change in support, and equality forces the original effects to be projectors. The projective rigidity theorem then identifies them.

- [Mathematical proof](proof.md) and [notation](NOTATION.md).
- [Single Lean source](submission/Solution.lean), containing the two registered targets `PC000277.cglmp_fourier_optimal` and `PC000277.cglmp_fourier_rigid`. Its only import is Mathlib.
- [Checker output](check_output.txt), [verification log](log.md), and [redacted research record](trace/AI_TRAJECTORY.md).

In the authenticated benchmark environment, run its original verifier on the `submission` directory. The source is complete with Lean 4.35.0 and the problem's pinned Mathlib; it needs no local proof modules or generator.

The Lean source adapts the Apache-2.0 Physical Superintelligence development at revision `e5dd29ca987a15c883f3a19a97372acf155b617c`. See [LICENSE](LICENSE), [NOTICE](NOTICE), and the attributions in the proof and source.
