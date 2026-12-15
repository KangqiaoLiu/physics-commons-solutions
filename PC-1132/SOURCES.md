# Sources and provenance

1. [Physics Commons PC-1132: The second-order constant for critical Riesz energy on the two-sphere](https://openrsi.foundation/openrsi-physics/#commons/p/PC-1132). The problem page lists the projected-patch upper bound as previous progress and identifies the matching lower bound as the open step.
2. J. S. Brauchart, D. P. Hardin and E. B. Saff, [The next-order term for optimal Riesz and logarithmic energy asymptotics on the sphere](https://arxiv.org/pdf/1202.4037#page=14), §4.1, Conjecture 5 and §5.3. Origin of the second-order coefficient.
3. S. Steinerberger, [A set of points on the sphere with small Riesz energy](https://arxiv.org/html/2607.08049v1), Theorem and §§2–6. Projected triangular patches for the upper bound.
4. [OpenAI/math, sharp Gaussian minorants](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/Triangular/Schwartz/GaussianPair.lean). The planar interpolation theorem and substantial parts of its proof are reused. The adaptation verifies the compressed arithmetic certificates in Lean. See [the guide](SHARP_PLANAR_GUIDE.md).
5. [KitaKen1/riesz-energy-spheres, subcritical sphere comparison](https://github.com/KitaKen1/riesz-energy-spheres/blob/d539850b0e90165c6a51d5e01f88c71dce2f69ea/lean/Riesz/SphereRieszLowerMain2.lean). The formalization adapts spherical geometry and measure-theoretic lemmas and gives a separate critical logarithmic argument.
6. [KitaKen1/erdos-979-k3, Eisenstein ring](https://github.com/KitaKen1/erdos-979-k3/blob/70c6c8532ed03657689cad654ff9753d131353cd/lean/K3Lean/EisensteinRing.lean). The formalization adapts the ring implementation to count triangular lattice norms.

The Lean source and its notices identify the pinned source revisions, adapted components, and Apache-2.0 license.
