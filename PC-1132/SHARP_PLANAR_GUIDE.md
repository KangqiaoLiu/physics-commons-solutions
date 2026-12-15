# Why the planar comparison is sharp

Section 3 uses the Gaussian $g_\alpha(p)=e^{-\pi\alpha|p|^2}$ at $\alpha=t/\pi$. The key is to make the minorant $f_\alpha$ exact at every nonzero point of the unit-density triangular lattice $\Lambda$ while making its Fourier transform vanish at every nonzero point of $\Lambda^*$. Poisson summation then identifies the lower bound $\widehat f_\alpha(0)-f_\alpha(0)$ with the full off-origin lattice sum $\Theta(t)$. The condition $\widehat f_\alpha\ge 0$ makes the same comparison valid for arbitrary point configurations.

**Simultaneous interpolation.** With $b=\sqrt3/2$, the radial coordinate $\xi=b|p|^2$ takes positive integer values away from the origin on both lattices. Their values belong to fifteen residue classes modulo 36 (`A_radial_node`, `dualA_radial_node`). The construction interpolates on all positive integers in these classes. A product of squared sine factors has double zeros there and supplies basis functions for prescribing values and first derivatives. Fourier transformation interchanges two radial Schwartz functions (`actualSchwartz_fourier_side`). Their interpolation conditions prescribe Gaussian contact on the first side and a double zero on the second (`actual_interpolation`).

**Controlling the infinite system.** Adding and subtracting the two sets of equations separates them into two systems. In each, the first ten nodes give twenty conditions. Eliminating this finite block leaves a contraction on the absolutely summable tail coefficients (`splitOperator_norm`, `splitQ_lt`). The resulting correction satisfies the full interpolation equations and has tail norm below $3\times10^{-9}$ on each side (`actualTail_full_equations`, `actualTail_norm`).

**From rational bounds to global inequalities.** For $\alpha\ge1$, the rate enters through $z=[\pi(\alpha/b-17/50)]^{-1}$. The eight parameter combinations lie in one bounded polytope (`actualParameter_mem`). Directed interval arithmetic encloses the transformed basis data and the coefficients for both sides (`jetMatrixTable_mem`, `verifiedA`). Up to $\xi=29/2$, Bernstein coefficient bounds and Taylor remainder estimates give both signs. On $[29/2,23]$ and beyond, quadratic lower bounds on the sine product absorb the curvature error near its zeros. These three regions yield $f_\alpha\le g_\alpha$ and $\widehat f_\alpha\ge0$ everywhere (`global_signs`, `actualSchwartz_signs`).

For $0<\alpha<1$, the two-dimensional Fourier scaling of the Gaussian gives
$$
 f_\alpha=g_\alpha-\alpha^{-1}\widehat f_{1/\alpha},
 \qquad \widehat f_\alpha=\alpha^{-1}(g_{1/\alpha}-f_{1/\alpha}).
$$
Each contact condition now follows from the other side at the reciprocal rate (`reciprocalGaussianPair`). This completes the construction in `OAI.AtomicTriangular.sharp_gaussian_minorants`.

The construction follows [OpenAI's triangular-lattice proof](https://github.com/openai/math/tree/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/Triangular) under Apache-2.0. The compact Lean adaptation replaces large tables by exact signed-integer products with proved digit bounds, outward rounding and a certified partition for the sine estimates.
