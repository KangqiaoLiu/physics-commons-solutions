# PC-2227: exponential effective-dimension comparison for all sufficiently large chain lengths

## Theorem and scope

There is a fixed, cell-translation-invariant finite-range spin Hamiltonian with two spin-1/2 sites per cell, a deterministic cell-product preparation, and a norm-one cell observable such that, for **every sufficiently large integer** cell count $L$, the shell $|E|\le L^{2/3}$ in the full half-filled, zero-cell-momentum sector retains weight $W\to1$. In this shell,

$$D_{\rm eff}=2^L W,\qquad \log D(L)=L\log4+O(\log L),$$

and the fraction of eigenvectors whose observable expectation differs from the microcanonical mean by at least $1/4$ is bounded in every energy eigenbasis by

$$\frac{N_{\rm atyp}}{D(L)}\le\frac{2\,4^L}{D(L)}\exp[-2L I(25/28)],\quad I(q)=\tfrac12[(1+q)\log(1+q)+(1-q)\log(1-q)].$$

The atypical set is nonempty for all sufficiently large $L$. In particular $D_{\rm eff}\ge D(L)e^{-0.75L}$ and $N_{\rm atyp}/D(L)\le e^{-0.90L}$ eventually. In spin-site units divide both rates by two. The spin Hamiltonian has density-dependent hopping after a cell-local unitary and maps to free fermions by undoing this unitary and applying Jordan–Wigner. No additional conserved-charge restriction is imposed. This is an analytic existence result for the public problem, not a proof of the registered tilted-field Ising milestone. The official checker has not been run.

## 1. Fixed local model and preparation

Order the spin registers as $A_j,B_j$ on a ring. On each cell let $n=(1-Z)/2$, and let $s^+$ and $s^-$ increase and decrease occupation, respectively. The spin realization of a directed fermionic hop from $u$ to $v$ uses $s_v^+(\prod_{w\in\text{interior arc}}Z_w)s_u^-$ along the local arc in one or two consecutive cells; take its adjoint for the reverse direction. The arc through the seam is a translated copy of the bulk spin term. Onsite number terms are unchanged. Conjugate the resulting spin Hamiltonian by the cell-local unitary $U=\prod_j e^{i\pi n_{j,A}n_{j,B}}$. Its undressed fermionic representative in the fixed $N=L$ sector is

$$H_0=\sum_m c_m^\dagger [f(k_m)\sigma_x+\delta\sigma_z]c_m,$$
$$f(k)=b+\tfrac12(\cos k+\alpha\sin k),\quad b=1/64,\quad \alpha=\sqrt[3]{2},\quad \delta=\pi/1000.$$

Here $k_m=2\pi(m+\epsilon)/L$, with $\epsilon=0$ for odd $L$ and $\epsilon=1/2$ for even $L$. For example, with $c_j=L^{-1/2}\sum_m e^{ik_m j}c_m$, the onsite matrix is $b\sigma_x+\delta\sigma_z$, and the directed hopping $c_{j+1}^\dagger T c_j+\mathrm{h.c.}$ uses $T=(1+i\alpha)\sigma_x/4$. The spin terms act in at most two neighboring cells; the seam prescription is the same translated local spin term for all parities. Its fermionic twist is $\tau=(-1)^{N-1}$: when the hop crosses the seam, the local and complementary Jordan–Wigner strings partition the occupations other than the two endpoints, totaling $N-1$. Twisted fermionic translation also equals physical spin translation in this sector. If $u$ occupied orbitals cross the seam, reordering the translated fermionic creation operators contributes $(-1)^{u(N-u)}$, and the twist contributes $\tau^u$; their product is one, since $u(2N-u-1)$ is even. Conjugation by $U$ dresses each intercell hop $c_{j+1,a}^\dagger c_{j,b}$ by $(1-2n_{j+1,\bar a})(1-2n_{j,\bar b})$, where the bar denotes the other orbital. The resulting occupation-dependent spin interactions have the same spectrum as the free representative.

Write $X_j=c_j^\dagger\sigma_x c_j$, $Y_j=c_j^\dagger\sigma_y c_j$, $Z_j=c_j^\dagger\sigma_z c_j$; these vanish on the empty and doubly occupied cell and obey the Pauli algebra on the one-particle cell. All three commute with $U$. Prepare the product of local one-particle $+y$ orbitals $(|A\rangle+i|B\rangle)/\sqrt2$ in every cell. This requires only a fixed-depth local spin circuit (one cell gate on each cell). It is unchanged by $U$, has $N=L$ and physical momentum zero. Equivalently, up to a common Fourier determinant phase, it fills the same $+y$ orbital at every allowed momentum. Each momentum is singly occupied with equal squared overlap $1/2$ with either band because its Bloch Hamiltonian lies in the $xz$ plane. The product of all momentum phases is $(-1)^{L-1}e^{2\pi i\epsilon}=1$, including the even twisted case. All $2^L$ one-particle-per-momentum band configurations thus belong to the physical sector, which also contains configurations with empty and doubly occupied momenta.

## 2. Rational independence of the band energies for every length

Write $f_m=f(k_m)$, $u_m=f_m^2$, and $e_m=\sqrt{u_m+\delta^2}>0$. We first show that the $u_m$ are pairwise different for every $L$. All $\cos k_m,\sin k_m$ lie in a cyclotomic field (adjoin $i$ if necessary). The real cube root $\alpha$ cannot lie in any cyclotomic field: its generated cubic field is not normal over $\mathbb Q$ (the other roots of $x^3-2$ are nonreal), whereas every subfield of an abelian Galois extension is Galois. Consequently $a+\alpha b'=0$ with $a,b'$ in the common cyclotomic field forces $a=b'=0$.

If $f_m=f_n$, separation of the $1$ and $\alpha$ coefficients implies equal cosines and equal sines, hence $m=n$. If $f_m=-f_n$, separation implies $\sin k_m+\sin k_n=0$ and $\cos k_m+\cos k_n=-4b=-1/16$. But $2\cos k_m+2\cos k_n$ is an algebraic integer (a sum of roots of unity) and would be the nonintegral rational $-1/8$, impossible. Thus the squares are distinct. This also rules out $f_m=0$ by the same argument with $m=n$.

For a nonzero rational vector $d$, consider the algebraic function $G_d(t)=\sum_m d_m\sqrt{t^2+u_m}$ with the positive real branch for $t>0$. Its expansion as $t\to+\infty$ is

$$G_d(t)=t\sum_{n\ge0}\binom{1/2}{n}t^{-2n}\sum_m d_m u_m^n.$$

All displayed binomial coefficients are nonzero. If this function were identically zero, its first $L$ coefficients would give a Vandermonde system on distinct $u_m$, implying $d=0$. Therefore it is nonzero in the finite algebraic extension of $\overline{\mathbb Q}(t)$ generated by the square roots. Its minimal polynomial, after clearing denominators, has coefficients in $\overline{\mathbb Q}[t]$ and a nonzero constant coefficient polynomial $P_0(t)$ (otherwise the irreducible polynomial would be divisible by its indeterminate). The polynomial identity holds for the positive real branch, including $t=\delta$ by analyticity; all denominators cleared are nonzero at a transcendental $t$. If $G_d(\delta)=0$, then $P_0(\delta)=0$, contradicting transcendence of $\pi/1000$ over the algebraic numbers. This proves rational independence of the positive $e_m$.

For an occupation configuration put $s_m=n_{m,+}-n_{m,-}\in\{-1,0,1\}$. The energy $E=\sum_m s_m e_m$ uniquely determines the entire vector $s$, although it need not distinguish empty from doubly occupied modes at $s_m=0$. In particular the $2^L$ energies of the product preparation are distinct and each has weight $2^{-L}$. This conclusion handles distinct-energy projectors, not merely a choice of eigenbasis.

## 3. Shell concentration and dimension

Let $R=\sqrt{1+\alpha^2}/2$ and $F=b+R+\delta<1$, so $e_m\le F$. The product-state energy distribution is a sum of independent uniform signs times $e_m$. From $\cosh x\le e^{x^2/2}$,

$$1-W\le 2\exp[-L^{1/3}/(2F^2)].$$

Every retained energy has normalized weight $2^{-L}/W$, giving $D_{\rm eff}=2^L W$ exactly. The normalized shell projection changes any norm-one observable expectation by at most $2\sqrt{1-W}$ (trace distance for pure states).

The full spin $N=L$, zero-cell-momentum dimension $D_0$ is at least $\binom{2L}{L}/L\ge 4^L/[L(2L+1)]$, by tracing the zero-momentum projector: spin translation permutes number-basis configurations with nonnegative traces. For a counting upper bound, use the auxiliary Fock space of all $2L$ independent band occupations with the *same twist as the physical $N=L$ block*. This does not identify other physical parity blocks with that auxiliary spectrum. The number of configurations outside the energy window is at most $2\,4^L e^{-L^{1/3}/F^2}$, since each independent difference of Bernoulli occupations has moment-generating function $\cosh^2(te_m/2)$ and their product is at most $e^{t^2LF^2/4}$. Simultaneous energy/number/momentum diagonalization gives the physical sector count bounded by the auxiliary count. Therefore

$$4^L/[L(2L+1)]-2\,4^L e^{-L^{1/3}/F^2}\le D(L)\le4^L.$$

This proves the stated dimension exponent, and the effective-dimension deficit exponent tends to $\log 2$.

## 4. Atypical count in every eigenbasis

Use $A_j=(7X_j+24Y_j)/25$, a norm-one operator with initial expectation $24/25$. Let $S_X=\sum_j X_j$ and $S_Y=\sum_j Y_j$. Fourier transformation expresses both as sums of same-momentum bilinears. In the band basis, $\sigma_x$ has diagonal entries $\pm f_m/e_m$ and an off-diagonal part; $\sigma_y$ has zero diagonal. The off-diagonal bilinears switch a single momentum's band and change energy by $\pm2e_m\ne0$. Hence on the entire energy eigenspace,

$$P_E S_X P_E=\Big(\sum_m s_m f_m/e_m\Big)P_E,\quad P_E S_Y P_E=0.$$

The formula also holds on the physical momentum-zero shell, and rational independence ensures that the scalar is the same for every vector of a degenerate eigenspace. Translation invariance of any zero-momentum eigenvector then gives $\langle A_j\rangle=(7/25L)Q_w$ with $Q_w=\sum_m s_m f_m/e_m$. A uniform orbital rotation by $\sigma_y$ swaps the bands, preserves particle number and momentum, and sends $H_0\mapsto-H_0$, $S_X\mapsto-S_X$; thus the symmetric shell has zero trace of the compressed $S_X$ (and of $S_Y$), so its microcanonical $A_j$ mean is zero. This transformation can be implemented locally on the cells and commutes with the translation operator. The shell-projected initial state has expectation $24/25+o(1)$, separated from the zero microcanonical mean for this same observable.

For auxiliary uniform Fock occupations and $w_m=f_m/e_m$ with $|w_m|\le1$,

$$\mathbb E e^{\lambda Q_w}=\prod_m\cosh^2(\lambda w_m/2)\le\cosh^{2L}(\lambda/2).$$

Optimizing the Chernoff bound at $\lambda=2\operatorname{atanh}(q)$ gives $\Pr(|Q_w|\ge qL)\le2e^{-2LI(q)}$. Atypicality at $1/4$ implies $|Q_w|\ge(25/28)L$. Since each energy eigenspace has a scalar expectation on the zero-momentum sector, counting the occupation basis counts the dimension of atypical eigenspaces, independently of the eigenbasis. Restriction to the sector and shell gives the theorem's fraction bound. The strict inequalities $\log 2<0.75<0.90<2I(25/28)$ can be certified by elementary series: $e^{3/4}>2$ using its first three terms, and the first four terms of $2I(q)=\sum_{n\ge1}q^{2n}/[n(2n-1)]$ exceed $0.90$ at $q=25/28$. Numerically $2I(25/28)=0.9684948469\ldots$.

## 5. Atypical states really occur in the narrow shell

Choose the one-particle-per-momentum sign configuration $s_m=\operatorname{sgn}(f_m)$. Then $Q_w=\sum_m |f_m|/e_m$. Its energy differs from $\sum_m f_m=bL$ by at most $\delta L$ because $0\le\sqrt{x^2+\delta^2}-|x|\le\delta$; the trigonometric sums vanish for $L\ge2$. Its initial energy thus has magnitude less than $0.02L$. The following elementary estimates hold for both twisted grids at all sufficiently large $L$:

- The fraction with $|f_m|<0.05$ is less than $0.05$. The limiting fraction is $(\arcsin((0.05-b)/R)-\arcsin((-0.05-b)/R))/\pi$, which is less than $0.05$: $R>3/4$, both arguments have magnitude below $0.09$, and the derivative of $\arcsin$ there is less than $1.01$. Shifted uniform grids converge to the same interval measure.
- At least $L/5$ modes have $f_m\ge1/2$, and at least $L/5$ have $f_m\le-1/2$. Their limiting fractions are $\arccos((1/2-b)/R)/\pi$ and $\arccos((1/2+b)/R)/\pi$, respectively, exceeding $1/5$ because both arguments are below $0.69<\cos(\pi/5)$.
- On the other $95\%$ of the grid where $|f_m|\ge0.05$, $|f_m|/e_m>0.99$, since $\delta<0.004$.

If the starting energy is positive, flip signs at modes with $f_m\ge1/2$ until it crosses zero; if negative, use modes with $f_m\le-1/2$. Each flip moves the energy toward zero by at least one; at most $\lceil0.02L\rceil$ flips are needed, and overshoot is at most $2F$. Each flip reduces $Q_w$ by at most 2. Thus the final configuration is in the window eventually, and

$$Q_w/L\ge0.95\cdot0.99-0.04-O(1/L)=0.9005-O(1/L)>25/28.$$

It remains at one particle per momentum and hence in the specified physical sector. Its vector $s$ has no zeros; rational independence makes its energy eigenspace one-dimensional within that sector. It is atypical in every shell energy eigenbasis. The asymptotic rarity estimate is therefore not vacuous.

## 6. Relation to earlier work and remaining scope

The previous odd-prime and composite-length constructions used a band-independent orbital axis and a trigonometric energy with arithmetic relations. The new noncommuting onsite orbital field makes the energies square roots of distinct algebraic shifts. This establishes independence at a single fixed transcendental field for all lengths, with no size-dependent couplings. A fixed product orbital orthogonal to the Bloch plane retains uniform band weights. These are the mechanisms that remove the remaining length restriction. The use of the specific exactly specified coupling constants is mathematical; no robustness to generic perturbations or nonintegrable interactions is proved. The observable and the sector are fixed, not selected separately at each size. Repeated many-body energy gaps are possible; exponential time-fluctuation or thermalization-time bounds do not follow from the theorem.

The registered tilted-field Ising chain remains a separate partial result; see `supplement/ising_partial.md`, `supplement/strong_field.md`, and `supplement/xx_average.md`. Related work is discussed in `references.md`. An independent review by BoBo reported no flaw in this construction and reproduced its diagnostics; the submission does not claim an official checker pass. The accompanying finite diagnostics check constants, twisted momenta, occupations, shell counting, orbital weights, and atypical witnesses; rational independence and the asymptotic claims follow from the analytic proof rather than numerical tests.
