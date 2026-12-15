# The triangular finite part of inverse-square energy on the round sphere

Let $E_N(x)$ be the sum of inverse squared chord lengths over all ordered pairs of different points in a configuration $x=(x_1,\ldots,x_N)$ on the unit two-sphere, and write $M_N$ for its infimum. We show that
$$
\frac{M_N}{N^2}-\frac14\log N
\longrightarrow
\frac{H-\pi\log\pi}{4\pi}
=\log\!\left(\frac{(2\pi)^{3/4} e^{\gamma/2}}
{3^{1/4}\Gamma(1/3)^{3/2}}\right).
$$
This limit gives the $N^2$ coefficient predicted for $d=2$ in [Brauchart, Hardin and Saff, §4.1, Conjecture 5](https://arxiv.org/pdf/1202.4037#page=14). Here $H$ is the finite part of a planar triangular lattice sum, defined below, and $\gamma$ is Euler's constant. The geometric reason the same $H$ appears on both sides of the estimate is that we can place nearly flat pieces of the lattice on the sphere, while a planar Fourier inequality applies even to the most irregular spherical configurations. Averaging that inequality over the positions of a cap eliminates its dependence on the number of points inside the cap.

## 1. The lattice and its two regularizations

Put $b=\sqrt{3}/2$ and $\Lambda=b^{-1/2}\{(j+k/2,bk):j,k\in\mathbb Z\}$. This lattice has covolume one and shortest nonzero length $b^{-1/2}>1$. Let
$$
S(r)=\sum_{v\in\Lambda,\ 0<|v|<r}\frac{1}{|v|^2},
\qquad H=\lim_{r\to\infty}\big[S(r)-2\pi\log r\big].
$$
To prove existence, take the centered half-open parallelogram $P$ of the two displayed basis vectors, with coefficients in $[-1/2,1/2)$. It has area one, contains a neighborhood of zero and lies in the unit disk, since the squared norm of a point in its closure is at most $3/(4b)<1$. For $|v|\ge2$, Taylor expansion of $p\mapsto |v+p|^{-2}$ on $P$ gives
$$
\left||v|^{-2}-\int_{v+P}|z|^{-2}\,dz\right|\le C |v|^{-4}.
$$
Indeed the first-order term integrates to zero by central symmetry up to the boundary, and the Hessian along each segment is bounded by a constant times $|v|^{-4}$. Disjointness and unit area of the translates give $O(r^2)$ centers in the disk of radius $r$, so summation over dyadic annuli converges. The translates with $|v|<r$ contain the disk of radius $r-1$ and lie in the disk of radius $r+1$, up to null sets. After exclusion of $P$, integrating $|z|^{-2}$ over these disks contributes $2\pi\log r$ plus the same fixed constant up to $o(1)$. This proves the limit.

The heat regularization, with parameter $T>0$, satisfies
$$
K(T):=\sum_{v\in\Lambda\setminus\{0\}}\frac{e^{-T|v|^2}}{|v|^2}
=\pi\log(1/T)+H-\pi\gamma+o(1)\qquad (T\downarrow0).
$$
In fact $K(T)=\int_0^\infty e^{-y} S(\sqrt{y/T})\,dy$ by Tonelli. The centered integrand $S(\sqrt{y/T})-\pi\log(y/T)$ tends to $H$. For $0<T\le1$ it is bounded in absolute value by $C+\pi|\log y|$: above unit radius this follows from convergence of the centered sum, and below unit radius $S$ vanishes and $y<T$. Integration against $e^{-y}$ now gives the formula because $\Gamma'(1)=-\gamma$.

## 2. The spherical upper bound

The upper comparison uses projected triangular patches, following the geometric idea in [Steinerberger's construction](https://arxiv.org/abs/2607.08049). Here disjoint tiles give a row-by-row comparison with surface area outside a small neighborhood of each point.

Let $d$ denote chord length and $d\sigma$ the surface area element. A cap of chord radius $r\in[0,2]$ has area $\pi r^2$, because its height is $r^2/2$. Thus the area integral of $d(x,y)^{-2}$ outside that cap is $\pi\log(4/r^2)$ for $r>0$.

At a unit vector $c$, identify $c^\perp$ isometrically with the plane and use the chart
$$
\Phi_c(p)=\frac{c+p}{\sqrt{1+|p|^2}}.
$$
Its differential has singular values $(1+|p|^2)^{-1/2}$ and $(1+|p|^2)^{-1}$, hence the map contracts distances and its area factor is $(1+|p|^2)^{-3/2}$. A point at distance at most $u\le1$ from $c$ has inverse coordinate of length at most $u/(1-u^2/2)\le u+u^2$. If $|p|,|q|\le 3u$ and $0<u\le1/100$, then
$$
|p-q|\le W d(\Phi_c(p),\Phi_c(q)),\qquad W=1+4u.
$$
For example, putting $y=\Phi_c(p)$ and $z=\Phi_c(q)$, the identity $p-q=[y-z-(c+q)\langle c,y-z\rangle]/\langle c,y\rangle$ and orthogonal projection onto $c^\perp$ give the factor $(1+|q|)\sqrt{1+|p|^2}\le W$.

Choose $u=(4\pi/N)^{1/10}$, mesh spacing $a=(1-u)u^5$, and margin $\delta=u^4$. We work at sufficiently large $N$ that $u\le1/100$. A maximal family of centers $c_i$ at mutual distance greater than $u$ covers the sphere by closed $u$-caps. There are at most $16/u^2$ centers by disjointness of the caps of radius $u/2$. Give the centers an arbitrary order. In chart $i$ take points $\Phi_{c_i}(av)$ with $v\in\Lambda$ and $|av|\le3u$. Retain a point if its distance to $c_i$ is at most $u-\delta$ and its distance to each earlier center is at least $u+\delta$. Its tile is $\Phi_{c_i}(a(v+P))$. The tile lies within distance $a$ of the point and has area between $a^2/W^3$ and $a^2$, since its planar coordinates have length at most $4u$. Retained points of different charts have mutual distance at least $2\delta$, so all retained tiles are disjoint, including those of the same chart by injectivity and the half-open convention.

To count these tiles, discard the bands at chord radii between $u-2\delta$ and $u+2\delta$ about every center. Their combined area is at most $(16/u^2)8\pi u\delta=128\pi u^3\le4\pi u$. For every remaining point, use its first covering chart. Its inverse coordinate has length at most $2u$; the center of its planar tile is less than $a$ away, so it meets the $3u$ cutoff. The distance margin $2\delta$ and $a\le\delta$ ensure that this tile is retained. It follows that the number of retained tiles times $a^2$ is at least $4\pi(1-u)\ge Na^2$. Choose any $N$ of their centers.

In the row of a chosen point $x$, first count same-chart partners whose index differences have norm below $1/u$. Their distinct nonzero differences and the chart bound give at most $W^2 S(1/u)$ in the row multiplied by $a^2$. Every remaining partner at distance $d$ satisfies $Wd\ge a/u$, whether by separation of the charts or by the lower bound on its index difference. Write $r_0=(1-5u)a/u$. Then $d-a\ge r_0$ and $d+a\le Wd$, since $1/W\ge1-4u$ and $W\le4$. Consequently the integral of the inverse squared distance over this partner's tile is at least $a^2/(W^5d^2)$ and the whole tile is outside radius $r_0$. Disjointness therefore gives
$$
a^2\sum_{y\ne x}d(x,y)^{-2}
\le W^5[S(1/u)+\pi\log(4/r_0^2)].
$$
The bracket equals $\pi\log N+H-\pi\log\pi+o(1)$ by $u^{10}=4\pi/N$. Since $Na^2=4\pi(1-u)^2$ and $u\log N\to0$, summing over the $N$ rows proves the claimed upper bound.

## 3. A planar comparison valid for every configuration

Write $R=\sqrt{N/(4\pi)}$ and define the off-diagonal Gaussian sum per point by
$$
G_N(t)=\frac1N\sum_{i\ne j}\exp[-tR^2d(x_i,x_j)^2],\qquad t>0.
$$
The points may depend arbitrarily on $N$. The exact integral identity is
$$
4\pi E_N(x)/N^2=\int_0^\infty G_N(t)\,dt.
$$

We use the planar Gaussian minorant theorem in [OpenAI's triangular-lattice development](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/Triangular/Schwartz/GaussianPair.lean), with parameter $\alpha=t/\pi$. In the convention $\widehat f(w)=\int f(p)e^{-2\pi i\langle p,w\rangle}\,dp$, it supplies a real radial Schwartz function $f$ satisfying
$$
f(p)\le e^{-t|p|^2},\qquad \widehat f(w)\in[0,\infty),
\qquad f(v)=e^{-t|v|^2}\ (0\ne v\in\Lambda),
\qquad \widehat f(w)=0\ (0\ne w\in\Lambda^*).
$$
The dual $\Lambda^*$ consists of the vectors having integer pairing with every lattice vector. This is the substantive external theorem in the argument. Its precise Lean declaration is `OAI.AtomicTriangular.sharp_gaussian_minorants`. A compact implementation of the original construction checks the numerical certificates by exact integer inequalities and supplies their analytic extension to all positive parameters. The proof here uses the full theorem, with no inference from finitely many Gaussian parameters.

Put $m=\int_{\mathbb R^2} f$. For a fixed $0<u\le1$, take the disk $D$ about the origin of radius $u(1+2u)$ and set
$$
A_R(p)=R^2\int_D f(R(p-q))\,dq,\qquad B_R=\int_D A_R(p)\,dp.
$$
For each center $c$ on the sphere, let $I_c$ be the indices in its closed chord cap of radius $u$. Lift each corresponding point to $p_i=\Phi_c^{-1}(x_i)$. The bound $|p_i|\le u+u^2$ leaves a margin $u^2$ inside $D$. Uniformly in the center and all its points,
$$
|A_R(p_i)-m|\le\int_{|z|\ge Ru^2}|f(z)|\,dz.
$$
For fixed $u$ this is less than $u$ for all sufficiently large $N$. Also $A_R(p)\to m$ for every interior $p$, and $|A_R|\le\|f\|_1$, so $B_R\to\pi u^2(1+2u)^2m$.

Apply positive definiteness of $f(R(p-q))$ to the finite signed measure
$\sum_{i\in I_c}\delta_{p_i}-R^2\mathbf 1_D\,dp$. Fourier inversion expresses the quadratic form as the integral of a squared modulus against the nonnegative Fourier transform. Expanding yields
$$
\sum_{i,j\in I_c} f(R(p_i-p_j))
\ge 2\sum_{i\in I_c} A_R(p_i)-R^2 B_R .
$$
For $i\ne j$ the contraction of $\Phi_c$ and the minorant property bound the left summand above by the spherical Gaussian. On the diagonal we can restore its actual value $1$ by adding $1-f(0)$. Extending the $j$-sum to all points then gives
$$
\sum_{i\in I_c}\sum_j e^{-tR^2d(x_i,x_j)^2}
\ge |I_c|\,[2(m-u)+1-f(0)]-R^2 B_R .
$$
Only the cap indicators still depend on $c$. Integrating over all centers gives each row weight $\pi u^2$. Dividing by $N\pi u^2$ and subtracting the diagonal,
$$
G_N(t)\ge 2(m-u)-f(0)-B_R/(\pi u^2).
$$
First let $N\to\infty$ and then $u\downarrow0$. Poisson summation on the covolume-one lattice, with the specified dual zeros and contact values, gives
$$
\liminf_{N\to\infty}G_N(t)\ \ge\ m-f(0)
=\sum_{v\in\Lambda\setminus\{0\}}e^{-t|v|^2}=:\Theta(t).
$$
This step holds for each $t>0$. No measurable choice of minorants as $t$ varies is needed.

## 4. Matching the two time ranges

Fix $T>0$. Tonelli gives $\int_T^\infty\Theta(t)\,dt=K(T)<\infty$. The function $\min\{G_N,\Theta\}$ converges pointwise to $\Theta$ and is dominated by it, so
$$
\liminf_N\int_T^\infty G_N(t)\,dt\ge K(T).
$$
On the short interval, compare $\sum_i\delta_{x_i}$ directly with $R^2d\sigma$ using positive definiteness of the three-dimensional Gaussian. Its integral over area in the second variable is independent of the first point and equals $\pi(1-e^{-4tR^2})/(tR^2)$ by the cap law. Expanding the nonnegative discrepancy form and using $4\pi R^2=N$ gives
$$
G_N(t)+1\ge \pi(1-e^{-Nt/\pi})/t .
$$
For $X>0$,
$$
\int_0^X\frac{1-e^{-s}}s\,ds
=\log X+\gamma+\int_X^\infty e^{-s}\frac{ds}s.
$$
This follows by integrating by parts and using $\int_0^\infty e^{-s}\log s\,ds=-\gamma$. With $X=NT/\pi$ we obtain
$$
\int_0^T G_N(t)\,dt\ge \pi\log(NT/\pi)+\pi\gamma-T.
$$
Choose configurations within one unit of the infimum for each $N$. Their normalized error vanishes. Combining the two intervals,
$$
\liminf_N\left(4\pi M_N/N^2-\pi\log N\right)
\ge K(T)-\pi\log(1/T)+\pi\gamma-\pi\log\pi-T.
$$
Now send $T\downarrow0$. The heat finite part in Section 1 cancels both the singular logarithm and the Euler term, leaving $H-\pi\log\pi$. This matches the upper bound for the full sequence of integers $N$.

## 5. Evaluation of the constant

Let $\chi$ be the odd primitive character modulo three, taking values $0,1,-1$ on residues $0,1,2$. The squared length in $\Lambda$ is $(j^2+jk+k^2)/b$. The number of representations of a positive integer $n$ by $j^2+jk+k^2$ is $6\sum_{d\mid n}\chi(d)$. Indeed, this form is the norm of $j-k\omega$ for $\omega=e^{2\pi i/3}$. The Eisenstein integers are Euclidean for the norm, since their triangular fundamental parallelogram has covering radius at most $\sqrt3/2<1$. A prime $p\ne3$ splits exactly when the polynomial $X^2+X+1$ has a root over $\mathbb F_p$, equivalently when $3\mid p-1$; the prime $3$ ramifies. Unique factorization gives $e+1$ allocations for each split prime of exponent $e$, one for the ramified prime, and one or zero for an inert prime according as $e$ is even or odd. The six units give the leading factor. Thus for $s>1$
$$
Z(s)=\sum_{0\ne v\in\Lambda}|v|^{-2s}=6b^s\zeta(s)L(s,\chi).
$$
For $\epsilon>0$, summation by parts gives $Z(1+\epsilon)=2\epsilon\int_1^\infty S(r)r^{-1-2\epsilon}\,dr$. The expansion of $S$ proves $Z(1+\epsilon)=\pi/\epsilon+H+o(1)$: the contribution of a bounded remainder tending to zero vanishes by splitting the integral at a fixed large radius. Comparing with the pole of $\zeta$ of residue one and finite part $\gamma$ gives $6bL(1,\chi)=\pi$ and
$$
H=\pi\left(\log b+\gamma+\frac{L'(1,\chi)}{L(1,\chi)}\right).
$$

For clarity, the needed values at zero follow without evaluating a divergent series. For $j\ge0$ put $a_j=3j+1$ and replace the block $a_j^{-s}-(a_j+1)^{-s}$ by
$$
D_j(s)=a_j^{-s}-(a_j+1)^{-s}-\tfrac13[a_j^{-s}-(a_j+3)^{-s}].
$$
The corrections telescope to $1/3$ in the original half-plane. Their subtraction cancels the first derivative in the spatial variable, so on compact subsets of $\Re s>-1$ the new blocks are bounded by a constant times $a_j^{-\Re s-2}$, by the second derivative of $x^{-s}$. The resulting locally uniform analytic continuation gives $L(0,\chi)=1/3$. Differentiating and using the Gamma product yields
$$
\begin{aligned}
L'(0,\chi)
&=\lim_{m\to\infty}\log\left[(3m+1)^{-1/3}\prod_{j=0}^{m-1}\frac{3j+2}{3j+1}\right]\\
&=\log\Gamma(1/3)-\log\Gamma(2/3)-\tfrac13\log3 .
\end{aligned}
$$
Here the quotient $\Gamma(m+2/3)/\Gamma(m+1/3)$ is asymptotic to $m^{1/3}$. The functional equation for the primitive odd character relates $(3/\pi)^{(s+1)/2}\Gamma((s+1)/2)L(s,\chi)$ at $s$ and $1-s$ by a constant factor. Adding the logarithmic derivatives at zero and one, using $\psi(1)=-\gamma$ and $\psi(1/2)=-\gamma-2\log2$ for the logarithmic derivative $\psi$ of $\Gamma$, gives
$$
\frac{L'(1,\chi)}{L(1,\chi)}
=\gamma+\log(2\pi)-3\log\!\left[\frac{\Gamma(1/3)}{\Gamma(2/3)}\right].
$$
Finally, $\Gamma(1/3)\Gamma(2/3)=2\pi/\sqrt3$ gives the stated value of $(H-\pi\log\pi)/(4\pi)$.

To compare with the expression in [§4.1 of Brauchart, Hardin and Saff](https://arxiv.org/pdf/1202.4037#page=14), write $L(s,\chi)=3^{-s}[\zeta(s,1/3)-\zeta(s,2/3)]$ in terms of the Hurwitz zeta function. If $\gamma_1(a)$ is the coefficient of $1-s$ at the pole of $\zeta(s,a)$, the same comparison at $s=1$ gives
$$
\frac{H-\pi\log\pi}{4\pi}
=\frac{\gamma-\log(2\sqrt3\pi)}4+
\frac{\sqrt3}{4\pi}\,[\gamma_1(2/3)-\gamma_1(1/3)].
$$

## Implementation sources

The planar result and its proof architecture are from [OpenAI/math](https://github.com/openai/math/tree/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/Triangular). The Lean development also adapts the [Eisenstein ring implementation](https://github.com/KitaKen1/erdos-979-k3/blob/70c6c8532ed03657689cad654ff9753d131353cd/lean/K3Lean/EisensteinRing.lean) and parts of [KitaKen1's sphere development](https://github.com/KitaKen1/riesz-energy-spheres/tree/d539850b0e90165c6a51d5e01f88c71dce2f69ea). That project's [subcritical lower comparison](https://github.com/KitaKen1/riesz-energy-spheres/blob/d539850b0e90165c6a51d5e01f88c71dce2f69ea/lean/Riesz/SphereRieszLowerMain2.lean) treats $0<s<2$. In the critical case here, keeping the Gaussian time cutoff until after the large-$N$ limit makes the logarithmic cancellation explicit. The source carries the corresponding Apache 2.0 license, notices and change descriptions. The proof concerns the normalized limit displayed at the start.
