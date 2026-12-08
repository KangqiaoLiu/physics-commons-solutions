# A certified lower bound on the three-dimensional spherical-window number variance coefficient

Physics Commons PC-1325: https://openrsi.foundation/openrsi-physics/#commons/p/PC-1325

## 1. Statement

Let $\mathcal X$ be a stationary point process in $\mathbb R^3$ of intensity one with finite second moments of its counts in bounded sets. Let $N(R)$ count its points in the ball of radius $R$ about the origin, and put

$$B(\mathcal X)=\lim_{T\to\infty}\frac1{T-1}\int_1^T\frac{\operatorname{Var}N(R)}{R^2}\,dR.$$

A periodic point pattern at unit number density is identified with the stationary process obtained by translating it uniformly over a period cell. The same result applies to a deterministic pattern whose spatially averaged counting moments agree with those of a stationary process.

**Theorem.** Whenever $B(\mathcal X)$ is finite, it satisfies $B(\mathcal X)\ge L$, where $L$ is the explicit constant in Eq. (12) below and $L>0.80005$. The body-centered cubic lattice at unit number density has $B_{\rm BCC}<0.80865104$. Moreover, $L/B_{\rm BCC}>0.98936$. Thus the infimum of the coefficient over the stated class is strictly greater than $0.98936 B_{\rm BCC}$ and at most $B_{\rm BCC}$.

## 2. Spectral representation and a lower-bound principle

Use the Fourier convention $\widehat f(k)=\int_{\mathbb R^3}e^{-ik\cdot x}f(x)\,dx$. The reduced second moment measure $\gamma$ is defined by the stationary identity

$$\mathbb E\sum_{x,y\in\mathcal X}g(x,y-x)=\int_{\mathbb R^3}\int_{\mathbb R^3}g(x,z)\,d\gamma(z)\,dx$$

for nonnegative compactly supported test functions $g$. It includes the diagonal contribution $\delta_0$, because the intensity is one. Consequently $\gamma-\delta_0$ is a nonnegative measure. The covariance measure is $\gamma-dx$. Write $\nu$ for its Fourier transform divided by $(2\pi)^3$ in the stated convention. It is a nonnegative spectral measure. For any bounded compactly supported test function $h$ the variance of its linear statistic is $\int |\widehat h(k)|^2\,d\nu(k)$; see [1,2] for the general covariance and diffraction formulation.

The Fourier transform of a ball indicator is $4\pi[\sin(kR)-kR\cos(kR)]/k^3$, with $k=|\boldsymbol k|$. For every $k>0$,

$$\lim_{T\to\infty}\frac1{T-1}\int_1^T\frac{|\widehat{\mathbf1}_{B_R}(\boldsymbol k)|^2}{R^2}\,dR=\frac{8\pi^2}{k^4}. \tag{1}$$

Indeed, the average of $\cos^2(kR)$ tends to $1/2$, and the terms containing $\sin(kR)/(kR)$ vanish in the average. If $B$ is finite, there can be no atom at $k=0$, since the normalized squared transform at zero grows as $R^4$. Fatou's lemma then gives $8\pi^2\int_{k>0} k^{-4}d\nu\le B$. The normalized squared transform is bounded by $64\pi^2/k^4$ for all $R\ge1$, so dominated convergence gives the equality

$$B=8\pi^2\int_{k>0} k^{-4}\,d\nu(k). \tag{2}$$

Suppose that $f$ is a continuous, compactly supported, even function such that

$$f(x)\ge0,\qquad \widehat f(k)\le 8\pi^2/k^4\quad(k\ne0),\qquad |\widehat f(k)|=O(k^{-4})\quad(k\to\infty). \tag{3}$$

Since $\widehat f$ is bounded near zero, Eq. (2) implies that it is integrable against $\nu$. The distributional Fourier identity extends to this $f$: convolve $f$ with a nonnegative even smooth compactly supported approximate identity of integral one. The functions converge uniformly to $f$ on a fixed compact set, while their Fourier transforms are bounded in absolute value by $|\widehat f|$. Passing to the limit on both sides gives

$$B\ge\int\widehat f\,d\nu=\int f\,d\gamma-\int f(x)\,dx\ge f(0)-\int f(x)\,dx. \tag{4}$$

The last step uses the self-pair contribution and nonnegativity of the remaining pair measure. This bound is independent of the type of diffraction spectrum and of the spatial ordering of the process.

For a periodic pattern with cell matrix $H$, $m=|\det H|$ points in its cell, and fractional basis coordinates $x_j$, Eq. (2) reduces to

$$B=8\pi^2\sum_{h\in\mathbb Z^3\setminus\{0\}}\frac{|m^{-1}\sum_{j=1}^m e^{2\pi i h\cdot x_j}|^2}{|2\pi H^{-T}h|^4}. \tag{5}$$

This is the spherical-window variance coefficient in the normalization of the problem; the reciprocal-lattice formulation for periodic configurations is standard [2,3].

## 3. Compactly supported radial test function

Let $U_1,U_2,\ldots$ be independent uniform unit vectors on the sphere $S^2$ and $X_n=U_1+\cdots+U_n$, with $X_0=0$. Their characteristic functions are $\mathbb E e^{-ik\cdot X_n}=\operatorname{sinc}(|k|)^n$, with $\operatorname{sinc} z=\sin z/z$ and its continuous value at zero. Take rational coefficients $c_0=1,c_1,\ldots,c_J$, with $J=15$, given in `certificate.json`, and let $a=17013/50000$. Define

$$F(u)=\sum_{j=0}^{J}c_j u^j,\qquad f(x)=-\pi\sum_{j=0}^{J}c_j\,\mathbb E|x+a X_{2j}|. \tag{6}$$

The certificate satisfies $F(1)=F'(1)=0$. The distribution of $X_{2j}$ is rotationally invariant, with $\mathbb E|X_{2j}|^2=2j$. Conditional on its length $w$, the mean distance from a point of length $r>0$ to a vector of length $aw$ with uniform direction is

$$r+\frac{a^2w^2}{3r}-\frac{(aw-r)_+^3}{3raw}.$$

This identity follows by integrating the square root of $r^2+a^2w^2+2raw\cos\theta$ over uniform $\cos\theta\in[-1,1]$. For $w=0$ the last term is assigned zero. The constant and quadratic-moment terms cancel in (6) because $F(1)=F'(1)=0$. Therefore $f(x)=0$ for $|x|\ge2Ja$. It is continuous everywhere and radial.

Distributionally, $\Delta^2(-\pi|x|)=8\pi^2\delta_0$. Applying this identity to (6) and taking the Fourier transform gives

$$\widehat f(k)=\frac{8\pi^2}{|k|^4}F\big(\operatorname{sinc}^2(a|k|)\big),\qquad k\ne0. \tag{7}$$

The continuous extension to $k=0$ is obtained from $\operatorname{sinc}^2 z=1-z^2/3+O(z^4)$ and the two zero conditions on $F$:

$$\int f(x)\,dx=\widehat f(0)=\frac{8\pi^2a^4}{9}C,\qquad C=\sum_{j=1}^{J}\binom j2 c_j. \tag{8}$$

Since $0\le\operatorname{sinc}^2 z\le1$, the Fourier inequality in (3) follows from $F(u)\le1$ on $[0,1]$.

## 4. Exact piecewise polynomial formula and sign certification

Let $W_n=|X_n|$ and set

$$H_n(r)=\mathbb E\frac{(W_n-r)_+^3}{W_n},\qquad n=2,4,\ldots,2J.$$

To calculate these functions, project $X_n$ onto a fixed unit vector. The projection is a sum of $n$ independent uniform variables on $[-1,1]$. By inclusion-exclusion, its probability density at $z>0$ is

$$p_n(z)=\frac{1}{2^n(n-1)!}\sum_{p=0}^{n/2-1}(-1)^p\binom np(n-2p-z)_+^{n-1}.$$

This formula also follows by differentiating the volume of the intersection of an $n$-dimensional cube with a half-space. Rotational invariance gives $p_n(z)=\int_z^n d\Pr(W_n\le w)/(2w)$, since the projection conditional on length $w$ is uniform on $[-w,w]$. Hence $W_n$ has density

$$\frac{w}{2^{n-1}(n-2)!}\sum_{p=0}^{n/2-1}(-1)^p\binom np(n-2p-w)_+^{n-2},\qquad w>0,$$

where the zeroth truncated power is the indicator of a positive argument. Integrating the density gives

$$H_n(r)=\frac{6}{2^{n-1}(n+2)!}\sum_{p=0}^{n/2-1}(-1)^p\binom np(n-2p-r)_+^{n+2},\tag{9}$$

$$M_n=\mathbb E W_n=\frac{2}{2^{n-1}(n+1)!}\sum_{p=0}^{n/2-1}(-1)^p\binom np(n-2p)^{n+1}.\tag{10}$$

Both integrals are elementary beta integrals. For example, the formulas give $M_2=4/3$ and $M_4=28/15$.

Combining Eq. (6) with the directional average in Sec. 3 yields, for $r>0$,

$$f(ar)=\frac{\pi a}{3r}\sum_{j=1}^J c_j H_{2j}(r),\qquad f(0)=\pi a A,\qquad A=-\sum_{j=1}^{J}c_j M_{2j}.\tag{11}$$

The function $G(r)=\sum_j c_j H_{2j}(r)$ is polynomial between consecutive even integers. Subdivide each such interval into four equal parts. For each integer $\ell=0,\ldots,4J-1$, represent $G((\ell+t)/2)$ in the degree-$2J+2$ Bernstein basis $\binom{2J+2}{k}t^k(1-t)^{2J+2-k}$, $0\le t\le1$. Similarly, represent $1-F(u)$ in the degree-$J$ Bernstein basis on $[0,1]$. All coefficients of both representations are nonnegative. The attached `verify.py` checks these statements using exact rational arithmetic: 1,980 real-space coefficients and 16 Fourier-space coefficients. Explicitly, for a monomial polynomial $P(t)=\sum_i p_i t^i$ of degree at most $D$, the coefficient of Bernstein basis element $k$ is $\sum_{i=0}^k p_i\binom{k}{i}/\binom{D}{i}$. Equation (9) supplies all monomial coefficients rationally. Thus the test function is nonnegative for all radii, including zero by continuity, and (7) gives the required Fourier inequality for all nonzero wave vectors. Its Fourier transform decays as $O(|k|^{-4})$ because $F$ is bounded on $[0,1]$.

Equations (4), (8), and (11) prove

$$B\ge L:=\pi aA-\frac{8\pi^2 a^4}{9}C.\tag{12}$$

The exact rational values of $A$ and $C$ are calculated from (10) and (8) by the verifier. They are approximately $0.9979277187$ and $2.2678638115$, respectively. With a certified rational enclosure for $\pi$ obtained from Machin's arctangent identity, the verifier proves $L>0.80005$ (the numerical value of the bound is approximately $0.80005248722$).

## 5. Certified BCC comparison

Let $b=2^{1/3}$ be the side of the conventional cubic BCC cell at density one. Its two basis points are $0$ and $(1/2,1/2,1/2)$ in fractional coordinates. The factor in the numerator of (5) is one for integer triples of even coordinate sum and zero for odd coordinate sum. Using $k^{-4}=\int_0^\infty t e^{-tk^2}dt$, split this integral at $b^2/(4\pi)$ and use the Gaussian Poisson summation formula on its lower interval. Define

$$g(s)=e^{-\pi s}-\pi\sqrt{s}\,\operatorname{erfc}(\sqrt{\pi s}),\qquad g(0)=1.$$

The resulting absolutely convergent Ewald expression is

$$\begin{aligned}B_{\rm BCC}={}&b\left[\sum_{h\in\mathbb Z^3}g(|h|^2)+\sum_{h\in\mathbb Z^3}g(|h+(1/2,1/2,1/2)|^2)-\frac12\right]\\&+\frac{b^4}{2\pi^2}\sum_{\substack{h\in\mathbb Z^3\setminus\{0\}\\ h_1+h_2+h_3\text{ even}}}\frac{(1+\pi |h|^2)e^{-\pi|h|^2}}{|h|^4}.\end{aligned}\tag{13}$$

For clarity, the direct-space part uses the identity

$$\int_0^{t_0}t^{-1/2}e^{-r^2/(4t)}dt=2\sqrt{t_0}e^{-r^2/(4t_0)}-\sqrt\pi r\operatorname{erfc}(r/(2\sqrt{t_0})).$$

This explains why $0\le g(s)\le e^{-\pi s}$. The verifier evaluates (13) with integer triples of infinity norm at most three. For the direct-space terms with $s\le7$, it uses the expression

$$g(s)=e^{-\pi s}-\pi\sqrt{s}+2\pi s\int_0^1e^{-\pi s t^2}dt.$$

Both exponential terms are enclosed above by the degree-180 Taylor polynomial of $e^{-x}$, integrating its coefficients for the integral. The Lagrange remainder is nonpositive because $x\ge0$ and the truncation degree is even. The arguments use rational lower bounds on $\pi$, and the prefactors and negative square-root term use the appropriate rational bounds. For the larger direct-space terms, $g(s)\le e^{-\pi s}<20^{-\lfloor s\rfloor}$ follows from $\pi>3$ and $e^3>20$. For reciprocal terms with $s\le10$ the same exponential enclosure is used, and for larger $s$ the simpler geometric bound suffices.

There are $24k^2+2$ integer triples of infinity norm $k\ge1$. Beyond the cutoff, each unshifted or half-shifted direct-space term is bounded by $20^{-\lfloor(k-1/2)^2\rfloor}$. The bound on each complete shell decreases by a factor less than $1/2$ for $k\ge4$, because the floor exponent increases by $2k$ and the multiplicity ratio is less than two. The sum of both direct-space tails is bounded by $4(24\cdot4^2+2)20^{-12}$. For the reciprocal tail, use $(1+\pi s)/s^2<5$ and $s\ge k^2$; the same geometric argument gives the bound $10(24\cdot4^2+2)20^{-16}$. Together with a rational enclosure for $b$, these estimates give a certified upper value $U<0.80865104$ (the displayed value is approximately $0.80865103060$). All the inequalities used to derive the rational upper enclosure are implemented in `verify.py`.

The verifier also proves the exact comparison of the lower and upper enclosures $L/U>98936/100000$. Since BCC is an admissible unit-density pattern, this proves the theorem. In particular, the possible fractional improvement over BCC in the coefficient is strictly below $0.01064$.

## 6. Physical interpretation and relation to the conjecture

The factor $k^{-4}$ in Eq. (2) expresses the strong contribution of long-wavelength density fluctuations to the radius-averaged spherical-window variance. The nonnegative function $f$ gives a contribution from each point's correlation with itself, while all correlations between distinct points contribute nonnegatively to its real-space integral. The Fourier inequality ensures that this contribution is bounded above by the variance coefficient even for patterns with continuous or singular diffraction. The estimate consequently limits the extent to which rearranging the particles can reduce the large-window variance.

The spectral representation and the surface-area scaling of number variance are established in [1–3]. The reciprocal lattice of BCC is FCC after normalization; Eq. (5) for a unit-covolume Bravais lattice is proportional to the Epstein zeta function of its normalized dual at exponent two. Luo and Wei [4] report FCC minimality for that exponent within the Bravais class. The bound (12) applies also to stationary processes outside that class and leaves open the exact minimum and the existence of a periodic or nonperiodic pattern with smaller coefficient than BCC.

## References

1. M. Björklund and M. Byléhn, *Hyperuniformity of random measures on Euclidean and hyperbolic spaces*, Math. Ann. **394**, 46 (2026). https://doi.org/10.1007/s00208-026-03349-0
2. S. Torquato and F. H. Stillinger, *Local density fluctuations, hyperuniformity, and order metrics*, Phys. Rev. E **68**, 041113 (2003). https://doi.org/10.1103/PhysRevE.68.041113
3. S. Torquato, *Hyperuniform states of matter*, Phys. Rep. **745**, 1–95 (2018). https://arxiv.org/abs/1801.06924
4. S. Luo and J. Wei, *On Sarnak–Strömbergsson conjecture*, arXiv:2609.17356 (2026). https://arxiv.org/abs/2609.17356
