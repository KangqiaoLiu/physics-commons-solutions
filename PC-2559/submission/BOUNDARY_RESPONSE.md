# PC-2559 — Equilibrium boundary absorption bounds for pinned β-FPUT
This equilibrium result does not establish the driven stationary hydrodynamic limit.

## Context and statement

PC-2559 asks for the full stationary diffusive limit of a pinned quartic chain with independent velocity flips, forcing at one end and a Langevin bath at the other. One ingredient of its proposed boundary condition is equilibrium absorption by the unforced semi-infinite free boundary. Darshan–Iacobucci–Olla–Stoltz, arXiv:2507.11319v2, Eq. (11), derive the boundary functional formally and test it numerically. Consider here only this equilibrium ingredient, at a fixed temperature T>0 and individual velocity flip rate γ>0.

For an unforced finite chain with free ends and flips at every site, or its semi-infinite equilibrium limit, write L=A+S on the canonical Gibbs L² space. The Hamiltonian generator A is skew-adjoint and S is the nonpositive, symmetric generator of the flips. The departure site is numbered 0 and its neighboring site 1. Put p=p₀, r=q₁−q₀, B=V''(r)=1+3r², k=k₀, and
\[
D_\eta(\omega)=T^{-1}\operatorname{Re}\langle p,(\eta+i\omega-L)^{-1}p\rangle,\qquad \eta>0.
\]
Use a complex Hilbert inner product conjugate-linear in the first slot. For finite chains of at least two sites, define \(M=(E[(B+k)^2+B^2])^{1/2}\). The same local expression is defined for the half-line. For all nonzero real ω, every Abel cluster value \(D(\omega)\) satisfies
\[
 \frac{2\gamma\omega^2}{E[(\omega^2-k-B)^2+B^2]+4\gamma^2\omega^2}
 \ \le\ D(\omega)\ \le\ \frac1{2\gamma},
\tag{1}
\]
and
\[
\left|\sqrt{D(\omega)}-\frac{\sqrt{2\gamma}}{\sqrt{4\gamma^2+\omega^2}}\right|
\le \frac{M}{\sqrt{2\gamma}\,|\omega|\sqrt{4\gamma^2+\omega^2}} .
\tag{2}
\]
In particular there is no compact nonzero-frequency interval with zero equilibrium boundary absorption at positive γ, and \(D(\omega)=2\gamma/\omega^2+O_{T,\gamma,k}(|\omega|^{-3})\) at high frequency, uniformly in chain length. The quantifier on Abel cluster values is intentional. This argument also gives an a.e. actual Abel limit and an absolutely continuous spectral measure. Wherever the cosine integral defining the official functional exists as an ordinary improper integral, it equals its Abel limit. Nothing here says the actual forced steady state produces this functional for all forcing frequencies as the chain length grows.

## Proof

Let \(z=\eta+i\omega\), \(R_z=(z-L)^{-1}\), and \(\|u\|_\eta^2=\eta\|u\|_2^2+\langle u,-Su\rangle\), with the real quadratic form interpretation in the infinite setting. Dissipativity and skew-adjointness imply \(\|R_z f\|_\eta^2=\mathrm{Re}\langle R_zf,f\rangle\). If \(S f=-2\gamma f\), projection onto that eigenspace or quadratic-form Cauchy–Schwarz gives
\[
\|R_z f\|_\eta\le\|f\|_2/\sqrt{\eta+2\gamma}.
\tag{3}
\]
In particular this applies to \(p\), and \(\|p\|_2^2=T\), which yields the upper bound.

Local Hamiltonian differentiation gives \(Ap=V'(r)-kq_0\) and \(A^2p=Bp_1-(k+B)p_0\). Thus \(S Ap=0\) and \(S A^2p=-2\gamma A^2p\). Set \(\psi=p-Ap/\bar z\). Then
\[
g=(\bar z-L^*)\psi=(\bar z+2\gamma)p-A^2p/\bar z.
\]
In equilibrium the momenta are independent centered Gaussians independent of positions, hence \(\langle\psi,p\rangle=T\) and
\[
\|g\|_2^2/T=E\bigl[|\bar z+2\gamma+(k+B)/\bar z|^2+B^2/|z|^2\bigr].
\]
Since \(Sg=-2\gamma g\), \(|\langle g,R_zp\rangle|\le\|g\|_2\|R_zp\|_\eta/\sqrt{\eta+2\gamma}\), and the left side equals \(T\). Dividing and taking η to zero proves the lower bound in (1).

For (2) use the exact rearrangement
\[
R_zp=\frac{p+Ap/z}{z+2\gamma}+\frac{R_z A^2p}{z(z+2\gamma)}.
\]
The first term has squared form norm \(((\eta+2\gamma)T+\eta\|Ap\|_2^2/|z|^2)/|z+2\gamma|^2\), since \(Ap\) is independent of momenta and \(S Ap=0\). Bound the norm of the second term by (3) and use both triangle inequalities; \(\|A^2p\|_2^2=T M^2\). This proves (2). At finite η the same displayed expressions give honest finite-volume bounds before any limiting argument. Domain details for polynomial test functions: prove in finite volume by smooth compact cutoffs, even in each momentum coordinate, and Gaussian/quartic Gibbs tail control. In infinite volume one may instead pass finite-volume estimates at η>0 through finite-time equilibrium convergence of boundary observables, plus \(|\langle p,e^{tL}p\rangle|\le T\) and dominated convergence. That passage requires the standard construction/convergence of the semi-infinite equilibrium dynamics; the finite-volume statements and bounds need no infinite-volume assumption.

The constants are uniform in the finite volume. The positional energy Hessian is bounded below by \(kI\), since \(V''\ge1\). The canonical Poincaré inequality for strongly log-concave position law gives \(E r^2\le2T/k\) by inversion symmetry and, applied to \(r^2\), \(E r^4\le (E r^2)^2+(8T/k)E r^2\le20(T/k)^2\). Thus \(M\) is bounded at fixed T,k uniformly in N. For the infinite-volume passage, \(\|Ap\|\) also uses a local moment of order six; the same Poincaré argument on \(r^3\) gives \(E r^6=\operatorname{Var}(r^3)\le (18T/k)E r^4\). Similar control applies to any free-end finite Gibbs approximants.

For the spectral statement let \(C(t)=E[p_0(t)p_0(0)]/T\), extended to negative times by stationary evenness. By Bochner, \(C(t)=\int e^{it\lambda}d\mu(\lambda)\) for a symmetric probability measure. Then \(D_\eta(\omega)=\int\eta/[(\omega-\lambda)^2+\eta^2]\,d\mu(\lambda)\). The uniform upper bound \(D_\eta\le1/(2\gamma)\) implies \(\mu=w(\lambda)d\lambda\), with \(0\le w\le 1/(2\pi\gamma)\), by weak convergence of the Poisson kernel tested against nonnegative compactly supported continuous functions. At every Lebesgue point of w, the Abel limit exists and equals \(\pi w(\omega)\). Hence (1) bounds that density below on compact intervals separated from zero, ruling out a hard upper absorption band edge at positive flip rate. This does not deny the main near-resonant band observed numerically, and does not apply at γ=0.

## Exact current balance, separate from Eq. (1)

In the actual finite driven chain, choose the symmetric energy convention \(e_x=p_x^2/2+kq_x^2/2+[V(r_{x-1})+V(r_x)]/2\), omitting nonexistent boundary bonds. The deterministic bond current rightwards is \(j_{x,x+1}=-(p_x+p_{x+1})V'(r_x)/2\). The flips conserve each local energy, and the external force on the last particle contributes instantaneous work \(a F(t/\theta)p_n\), with \(a=n^{-1/2}\). Integrate the mean local continuity equations over one period in a periodic stationary regime with finite current moments. Every bulk average current agrees, and the right-end equation gives \(\bar j_{x,x+1}=-a\,\overline{F p_n}\). Thus the scaled signed-current limit is equivalent to convergence of the scaled injected power; this identity gives the sign but not the nonlinear thermal response or temperature limit.

## What is missing

Uniform convergence of the phase-averaged forced stationary profiles and local equilibration at the driven end remain open. The equilibrium response estimate does not show nonlinear response uniform in n for amplitude n^-1/2, nor that local end temperature alone controls it. Diffusive replacement estimates and possibly selection of a solution of the nonlinear macroscopic boundary equation remain necessary. Even an absolute continuous spectral measure and an a.e. Abel limit do not justify every fixed-period ordinary integral by themselves.

## Upgrade: ordinary convergence at every nonzero frequency

The caveat above about exceptional frequencies can be removed for this equilibrium model. The following argument is separate from the bounds in (1)–(2) and replaces that caveat, not the caveat about the driven hydrodynamic limit.

### A uniform bound on the full resolvent

Let J be simultaneous reversal of **all** momenta, a unitary involution on the Gibbs L² space. Write \(u=u_e+u_o\) and \(f=f_e+f_o\) for the even and odd parts under J. The Hamiltonian generator interchanges these subspaces; the flip generator preserves each. Furthermore
\[
 -\langle u_o,Su_o\rangle\ \ge\ 2\gamma\|u_o\|^2 .
\tag{3a}
\]
For finite volume, expand in the orthogonal momentum-parity projections indexed by the set of coordinates at which a function is odd. On a component indexed by a set of cardinality m, \(S=-2\gamma m\). Total odd parity means m is odd and at least one. This proves (3a) without requiring a gap on the whole space, where there are conserved quantities.

For \(u=R_{\eta+i\omega}f\), the parity equations are
\[
 (\eta+i\omega-S)u_e-Au_o=f_e,\qquad
 (\eta+i\omega-S)u_o-Au_e=f_o.
\]
Take the imaginary part of \(\langle u_o,f_o\rangle-\langle u_e,f_e\rangle\). The mixed Hamiltonian terms add to a real number by skew-adjointness. Consequently
\[
 \omega(\|u_o\|^2-\|u_e\|^2)
     =\operatorname{Im}\{\langle u_o,f_o\rangle-\langle u_e,f_e\rangle\}.
\]
It follows that \(\|u\|^2\le2\|u_o\|^2+\|u\|\|f\|/|\omega|\). The real part of the full resolvent equation gives \(2\gamma\|u_o\|^2\le \operatorname{Re}\langle u,f\rangle\). Combining,
\[
 \|(\eta+i\omega-L)^{-1}\|\le \gamma^{-1}+|\omega|^{-1}
 \qquad(\eta>0,\ \omega\ne0).
\tag{4}
\]
This does not use harmonicity, pinning, or finite-volume mixing. It uses independent flips at *all* sites in the equilibrium system, and reversal symmetry of the Hamiltonian.

The bound implies \(i\omega\) is in the resolvent set for every \(\omega\ne0\): the resolvent identity gives operator-norm Cauchy convergence as \(\eta\downarrow0\), or one can use a Neumann series from \(\eta+i\omega\) for sufficiently small η. This also yields continuity of the response at nonzero real frequencies.

### Passage to the half-line without an assumption about a generator core

Here is one route to justify the finite-volume limiting step used above. The canonical position law for the finite free-ended pinned quartic chain has a transfer kernel
\[
 K(x,y)=\exp[-(k(x^2+y^2)/4+V(y-x))/T]
\]
and endpoint weights \(b(x)=\exp[-kx^2/(4T)]\). The real, symmetric kernel is Hilbert–Schmidt by the positive pinning and nonnegative nearest-neighbor potential. It is strictly positive, so the top eigenfunction can be taken strictly positive, is simple, and no other eigenvalue has the same modulus: the equality case of the triangle inequality for the integral operator forces any top-modulus eigenfunction to have constant phase almost everywhere. Writing \(\lambda\) for the top eigenvalue and \(\phi\) for the normalized positive eigenfunction, \(\lambda^{-k}K^kb\to\langle\phi,b\rangle\phi\) exponentially in \(L^2\). The half-line law starts with density proportional to \(b\phi\) and has transition kernel \(K(x,y)\phi(y)/[\lambda\phi(x)]\). Comparing the densities of the first m positions reduces to replacing \(\lambda^{-(N-m)}K^{N-m}b\) by \(\langle\phi,b\rangle\phi\) at the last coordinate of that block. Cauchy–Schwarz against \(\lambda^{-(m-1)}K^{m-1}b\), whose norm is bounded by \(\|b\|_2\), gives a total variation error \(C\vartheta^{N-m}\) for some \(\vartheta<1\). The momenta can be coupled identically since they are independent Gaussian at all volumes.

For equilibrium finite-time convergence take \(m=\lfloor N/2\rfloor\) and couple the first m Gibbs positions identically with that probability, and use identical velocity-flip clocks on this common block. Fix \(t_0<\infty\) and \(0<b_0<1/2\). With probability tending to one as \(C\to\infty\), uniformly over chain lengths, the paths in both equilibrium systems satisfy \(\sup_{0\le s\le t_0}(|q_j(s)|+|p_j(s)|)\le C(1+j)^{b_0}\) at all sites that are read in the comparison. Indeed strong log-concavity under pinning gives bounded moments of each local position of all orders (apply the one-dimensional marginal Poincaré bound recursively to powers, or the sub-Gaussian bound); momenta are Gaussian at deterministic times. Stationarity and the local integral inequalities
\[
 \sup_{s\le t_0}|q_j(s)|\le |q_j(0)|+\int_0^{t_0}|p_j(s)|\,ds,\qquad
 \sup_{s\le t_0}|p_j(s)|\le |p_j(0)|+\int_0^{t_0}|\mathrm{force}_j(s)|\,ds
\]
give the same uniform moment bounds for the supremum at a site. The flips do not change \(|p_j|\). Sum the resulting Markov bounds with moment order exceeding \(1/b_0\). This applies to the half-line Gibbs equilibrium dynamics (see Fritz–Funaki–Lebowitz, PTRF 99 (1994), Thm. 2.3, and the construction cited in Darshan et al. following Eq. (13)); its static local moment estimates also follow by convergence from finite volume.

On this event the difference of position and momentum magnitudes in the first m sites satisfies integral inequalities with a nearest-neighbor band matrix bounded in row-sum norm by \(C'(1+m)^{2b_0}\). This is the bound on the derivative of the cubic bond force when the positions satisfy the displayed envelope. The only external forcing of the difference is at the last site of the block, bounded by a constant times \((1+m)^{3b_0}\). Synchronous flips do not increase the difference in momentum magnitude. Since the initial differences vanish in that block, iteration of the integral inequalities gives at a fixed observation site j a multiple of
\[
 (1+m)^{3b_0} t_0\sum_{\ell\ge m-1-j}
      \frac{\big(C'(1+m)^{2b_0}t_0\big)^\ell}{\ell!}.
\]
The first nonzero power needs at least the number of edges separating j from the boundary of the coupled block. The tail tends to zero since \(2b_0<1\). Together with the Gibbs coupling and the cutoff probability this proves convergence in probability at fixed sites on every bounded time interval. Bounded continuous cylinder observables therefore have convergent stationary two-time correlations. For the momentum correlation use uniform higher moments.

Laplace transformation at Re z>0 and contraction now pass all finite-volume operator bounds to the half-line: for fixed bounded continuous cylinder f,g, \(\langle g,R_z f\rangle\) is the limit of its finite analogues, and the finite Gibbs \(L^2\) norms of f and g converge. Density of these observables gives (4) on the half-line. The odd-component bound \(\| (R_\eta f)_o\|\le\|f\|/\sqrt{2\gamma\eta}\) for η>0 follows in the same weak-test manner, by testing against odd cylinder g. The explicit moment bounds (1)–(2) pass at fixed η as well; the needed force moments are uniformly integrable by the local moment estimates.

### Removal of Abel regularization

For either volume, the contraction semigroup \(P_t=e^{tL}\) decomposes orthogonally into its fixed space and its complement: a fixed vector for a contraction is fixed by its adjoint (equality in Cauchy–Schwarz), and conversely. A fixed vector f has \(R_\eta f=f/\eta\). The just-proved bound on the odd component at real η implies such an f is even under simultaneous momentum reversal. In particular \(p_0\) is orthogonal to all fixed vectors. On the fixed-space complement, \(L^*\) has no eigenvector at zero, and by (4) the imaginary-axis spectrum can contain at most zero. The Arendt–Batty–Lyubich–Vũ strong-stability theorem therefore yields \(\|P_t p_0\|_2\to0\). For fixed \(\omega\ne0\),
\[
 \int_0^b e^{-i\omega t}P_t p_0\,dt
       =(i\omega-L)^{-1}(p_0-e^{-i\omega b}P_b p_0)
       \longrightarrow (i\omega-L)^{-1}p_0
\]
in the Gibbs \(L^2\) norm. This proves ordinary (not just Abel) convergence of the cosine transform of the equilibrium boundary momentum correlation at every nonzero frequency.

For a general smooth zero-mean drive \(F(s)=\sum_{m\ne0}F_m e^{2\pi i m s}\), the phase-averaged drive autocorrelation has Fourier coefficients \(|F_m|^2\). Bound (4) and the integrated semigroup identity give a bound uniform in truncation time and \(|m|\ge1\) for a fixed period θ. Thus the sum of \(|F_m|^2\) allows dominated convergence of the ordinary time integral, and the official equilibrium functional is
\[
 W(T;F,\theta)=\sum_{m\ne0}|F_m|^2D(2\pi m/\theta).
\]
It is strictly positive for every nonzero drive and positive flip rate. Equation (2) yields, for fixed waveform and temperature as \(\theta\to0\),
\[
 W(T;F,\theta)=\frac{2\gamma\theta^2}{(2\pi)^2}\sum_{m\ne0}\frac{|F_m|^2}{m^2}
              +O_{T,k,\gamma}\!\left(\theta^3 \sum_{m\ne0}\frac{|F_m|^2}{|m|^3}\right).
\]
The leading high-frequency coefficient is independent of pinning strength and temperature. The finite-volume bounds give a uniform version for free-ended equilibrium truncations. This establishes the analytic meaning of the proposed boundary functional, not that the forced right endpoint behaves at equilibrium, not the uniform nonlinear response of the driven stationary state, and not the macroscopic heat equation.

Source for the stability theorem: W. Arendt and C. J. K. Batty, *Tauberian theorems and stability of one-parameter semigroups*, Trans. Amer. Math. Soc. 306 (1988), 837–852. https://www.uni-ulm.de/fileadmin/website_uni_ulm/mawi.inst.020/arendt/downloads/pubbib/short/1988-AreBat-TbrThrStbOnPrmSmg.pdf

## Further upgrade: absolute integrability and a volume-uniform time tail

The operator estimate proves more than conditional convergence. Write \(B_0=-L(1-L)^{-1}=I-(1-L)^{-1}\), with \(\|B_0\|\le2\). In addition to (4), contraction gives \(\|R_{\eta+i\omega}\|\le1/\eta\). It follows that
\[
 K_\gamma:=\sup_{\operatorname{Re}z>0}\|R_zB_0\|<\infty
\]
with a constant depending only on γ, uniform in volume. For \(|z|\le1\), use \(R_z B_0=(I-zR_z)(1-L)^{-1}\), then split the estimate for \(|z|\|R_z\|\) according as \(\eta\) or \(|\omega|\) is at least \(|z|/\sqrt2\). For \(|z|\ge1\) use \(\|R_z B_0\|\le2\|R_z\|\) and the same split.

Here is a direct weighted Plancherel argument, avoiding assumptions about a spectral gap or mixing of the Gibbs measure. For fixed t>0 and f, set \(x(s)=1_{[0,t]}(s)P_s f\) and \(y(s)=\int_0^s P_{s-r}B_0 x(r)\,dr\). On \(0\le s\le t\), \(y(s)=sP_s B_0 f\). Laplace transformation at Re z=\(\eta>0\) yields \(Y(z)=R_z B_0 X(z)\). Thus
\[
 \int_0^\infty e^{-2\eta s}\|y(s)\|^2\,ds
  \le K_\gamma^2\int_0^t e^{-2\eta s}\|P_sf\|^2\,ds
  \le K_\gamma^2 t\|f\|^2 .
\]
Let \(\eta\downarrow0\) on the part \(s\in[t/2,t]\). Since \(\|P_sB_0 f\|\ge\|P_tB_0 f\|\) there, \(\|P_t B_0\|\le \sqrt{24/7}\,K_\gamma/t\). The identical argument applies to the adjoint semigroup, because \((R_{\bar z}B_0)^*=R_z^{L^*}B_0^*\). This is the α=1 case of the resolvent-to-decay mechanism in Batty–Chill–Tomilov, JEMS 18 (2016), Thm. 7.6 (DOI 10.4171/JEMS/605), given here with a short quantitative proof and uniform constants.

Take the boundary position \(q=q_0\). Then \(Lq=p_0\) and \(L^*q=-p_0\), first in finite volume; the signs follow from Hamiltonian differentiation and the flips acting trivially on q. The finite-volume statements alone suffice for the infinite-volume correlation result by taking the fixed-time limit already proved. Since \(Lq=-B_0(1-L)q\) and the analogue holds for the adjoint, the norms of \(P_t p_0\) and \(P_t^* p_0\) are at most \(C_\gamma(\|q\|+\|p_0\|)/(1+t)\). Splitting the equilibrium correlation at t/2 yields
\[
 \frac{|\langle p_0,P_t p_0\rangle|}{T}
 \le \frac{C_\gamma(1+k^{-1/2})^2}{(1+t)^2},
 \qquad t\ge0 ,
\tag{5}
\]
uniformly in volume and at fixed pinning strength k, because \(\|q\|^2\le T/k\) and \(\|p_0\|^2=T\). In particular the half-line boundary Green–Kubo integrals converge absolutely at every frequency and pass from finite-volume equilibrium truncations by dominated convergence. This strengthens the ordinary-convergence argument and avoids any need to assume ergodicity at zero frequency.

The zero-frequency integral vanishes: \(\int_0^b\langle p_0,P_t p_0\rangle\,dt=\langle P_b^*p_0,q\rangle-\langle p_0,q\rangle\to0\) in every finite truncation, using \(p_0=Lq\); the two expressions are zero in the limit by decay and oddness, respectively. The infinite-volume identity follows from (5). Combining (5) with \(|1-\cos \omega t|\le\min(2,\omega^2t^2/2)\) gives a volume-uniform low-frequency upper bound \(0\le D(\omega)\le C_{\gamma,k}|\omega|\). We do not claim that this is the exact low-frequency exponent. For nonzero frequencies (1) gives strict positivity, and (2) gives the universal leading high-frequency term. These conclusions concern only the unforced equilibrium boundary function in the official conjecture.
