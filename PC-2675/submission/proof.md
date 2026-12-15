# Proof of the registered one-band theorem

Let $T$ be the square-lattice hopping operator with amplitudes $1$ horizontally and $i/2$ vertically, in both directions. We take open compressions to the centered rectangles in the cut coordinates $x+y,x-y$, with integer aspect parameters $a,b>0$. For each fixed $\delta>0$, the diagonal entries are $\delta\omega_x$, where the same iid uniform $[-1,1]$ field is restricted to every volume. The counting laws include algebraic multiplicity. Below $z$ denotes complex energy and $U_\nu(z)=\int\log|z-\lambda|\,d\nu(\lambda)$ the logarithmic potential of a spectral probability. Its value at a point with a singularity is immaterial to statements in local $L^1$.

## 1. Expected logarithmic determinants and the first limit

For a finite set $\Lambda$ put $F(\Lambda)=\mathbb E\log|\det(H_{\Lambda,\delta}-zI)|$ at the fixed $z,\delta$. Conditional on every other onsite variable, this determinant is affine in $\omega_x$, with coefficient $\delta$ times the corresponding principal-minor determinant. That coefficient is nonzero almost surely by induction from the empty determinant, followed by finite-product Fubini; the affine function then has at most one real zero. For any complex $u$, the uniform law gives $\Pr(|\omega_x-u|<e^{-t})\le e^{-t}$ for $t\ge0$. Integrating this tail gives $\mathbb E\log|\omega_x-u|\ge-1$ and a uniform bound on its squared negative part. Together with a finite upper bound on the matrix norm, induction supplies integrability and
$$
F(\Lambda)\ \ge\ F(\Lambda\setminus\{x\})+\log\delta-1.
$$
Consequently $g(\Lambda)=F(\Lambda)-(\log\delta-1)|\Lambda|$ is nonnegative, increasing under inclusion, translation invariant, and bounded above by a constant times $|\Lambda|$. It is additive on hopping-disconnected pieces: for a common field the determinant factors across the actual block diagonal matrix, and one can take expectations of the integrable logarithms.

For Cartesian squares $Q_n$ define $c=\sup_n g(Q_n)/(n+1)^2$. Disjoint square cores separated by one unused layer give the lower bound $\liminf_{M\to\infty}g(Q_M)/M^2\ge g(Q_n)/(n+1)^2$ for each fixed $n$; the definition of $c$ gives the reverse upper bound as $M\to\infty$. For a large cut rectangle, the same buffered Cartesian cores give the same lower bound, since the fraction of missing pitch cells at fixed pitch tends to zero. To prove the reverse inequality, fix a cut rectangle with cut intervals $[-A,A]\times[-B,B]$. Its lattice points have equal parity in their two cut coordinates. Translates on even pitches $P=2A+2$ and $Q=2B+2$ preserve this parity. The cores are disconnected by an unused layer in a cut direction, because each actual neighboring hop changes each cut coordinate by one. A pitch cell has $PQ/2$ physical sites. The number of core sites is
$$
2AB+A+B+\mathbf1_{A\equiv B\; (\mathrm{mod}\;2)}.
$$
Pack these cells into large Cartesian squares, send the enclosing square size to infinity at fixed $A,B$, and then send $A=aL, B=bL$ to infinity. The pitch-to-core area ratio tends to one, so $g(\Lambda_L)/|\Lambda_L|\to c$ on every registered shape. Thus the expected potential at each fixed strength has the same limit on Cartesian squares and cut rectangles.

For concentration, replace just one onsite value by an independent draw. The conditional difference of the two log determinants is
$\log|\omega_x-u|-\log|\omega'_x-u|$; the same nonzero coefficient cancels. For $|u|>2$ the ratio of distances lies between $1/3$ and $3$, and for $|u|\le2$ the positive logs are bounded by $\log3$ while the squared negative parts obey the uniform tail above. Efron–Stein gives variance $O(1/|\Lambda_L|)$ for the normalized potential, summable in $L$ because $a,b\ge1$. Chebyshev and first Borel–Cantelli yield almost-sure convergence at each fixed energy without independence across volumes. Fubini yields, on a probability-one event at that chosen $\delta$, convergence for Lebesgue-almost every energy.

The finite spectral laws have common compact support by the hopping and onsite norm bound. On bounded energy sets, a log kernel clipped below at $\log\tau$ is continuous in the eigenvalue location, and removing the clip costs uniformly at most $2\pi\tau^2$ in local planar $L^1$. Therefore weak convergence among compactly supported laws implies local $L^1$ convergence of their potentials. Conversely the potential determines such a probability law. Indeed, circular averaging at fixed radius $r$ converts its logarithm kernel to $\log\max(r,|z-\lambda|)$ by Jensen's formula. A.e. equality passes to these averages for a.e. center by translations and Fubini. Subtracting the averages at $r$ and $2r$ gives a nonnegative continuous radial kernel supported in radius $2r$, with positive finite integral. The normalized kernels approximate the identity, so equality of the convolutions implies equality of the laws. Compactness and uniqueness now show that the random spectral laws converge weakly almost surely to the same deterministic law $\nu_\delta$ for each chosen $\delta>0$. No simultaneous almost-sure event for every real $\delta$ is required.

## 2. Removing disorder after the first limit

The clean Cartesian square of side $m$ is normal, with exact tensor sine diagonalization. Its eigenvalues are
$$
\lambda_{jk}=2\cos\frac{\pi j}{m+1}+i\cos\frac{\pi k}{m+1},
\qquad 1\le j,k\le m .
$$
Their empirical laws converge by Riemann sums to the independent cosine pushforward $\nu_0$. Write $P_\delta=U_{\nu_\delta}$ and $U_{0,\tau}$ for the potential of $\nu_0$ with the lower clip at $\log\tau$.

For an upper bound, use the sine basis and divide each column of the perturbed pencil by $\max(\tau,|\lambda_{jk}-z|)$. The clean normalized diagonal has norm at most one and the perturbation at most $\delta/\tau$. The normalized log determinant is bounded above by the clean clipped mean plus $\log(1+\delta/\tau)$. Taking large squares at fixed $\delta$ gives $P_\delta\le U_{0,\tau}+\log(1+\delta/\tau)$.

For the lower bound, the buffered pressure inequality for comparison side $m$ reads
$$
P_\delta(z)\ge w_m A_{\delta,m}(z)+(1-w_m)(\log\delta-1),
\qquad w_m=\frac{m^2}{(m+1)^2},
$$
where $A_{\delta,m}$ is the finite square's mean potential. Choose $m\asymp\delta^{-1/4}$ and exclude the union of disks of radius $\sqrt\delta$ around its clean modes. Outside these disks the clean inverse exists and has norm at most $1/\sqrt\delta$. Factoring the disordered pencil as the clean pencil times an identity plus a norm-$\sqrt\delta$ perturbation shows its normalized log determinant differs by at most $-\log(1-\sqrt\delta)$. The exceptional union has area at most $\pi m^2\delta\to0$. Clipping, using common compact support and then removing the clip, gives local $L^1$ convergence of $A_{\delta,m(\delta)}$ to $U_{\nu_0}$; the bounds are samplewise or integrable uniformly, so they apply to its mean. This needs no tracking or separation of individual dirty eigenvalues. The buffer loss $(1-w_m)(1+|\log\delta|)$ tends to zero. Integrating the two one-sided bounds on compact energy sets, first at fixed clip and then taking the clip to zero, gives $P_\delta\to U_{\nu_0}$ locally in $L^1$. The same compactness and uniqueness already established yield $\nu_\delta\Rightarrow\nu_0$ as $\delta\downarrow0$.

## 3. Identifying the exact support

The pushforward of independent uniform angles by $2\cos\theta_x+i\cos\theta_y$ has full support on $[-2,2]+i[-1,1]$. To compare it with the winding definition, at a fixed imaginary shift the two cosine curves are signed ellipses (line segments in the degenerate case). The first has horizontal semiaxis $2\cosh\mu_x$; the second has vertical semiaxis $\cosh\mu_y$. If $z$ is in the stated rectangle, the two filled sets, the horizontal ellipse and the vertical ellipse reflected and translated by $z$, intersect. Nonvanishing on the torus requires their boundary curves to be disjoint. Two such intersecting convex filled sets with disjoint boundary curves must have one strictly inside the other; the same conclusion holds when one is a segment, and two intersecting segments violate nonvanishing outright. Hence one actual coordinate loop has nonzero winding, including at the prescribed transverse angle. Conversely for $z$ outside the rectangle the unshifted torus is nonvanishing and both coordinate paths retrace line segments, so both windings vanish. The rectangle is exactly the registered Amoeba support.

This proves all three parts of the registered Lean statement in their required order.
