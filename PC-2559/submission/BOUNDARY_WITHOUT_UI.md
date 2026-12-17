# PC-2559: driven endpoint response without kinetic uniform integrability

The microscopic forcing period is held fixed. Use inward labels in this note: the driven right end is 0 and the Langevin bath is n. The dynamics are exactly those in [Darshan–Iacobucci–Olla–Stoltz, (1), (11)–(14)](https://arxiv.org/pdf/2507.11319), with \(V(r)=r^2/2+r^4/4\), pinning \(kq^2/2\), \(k>0\). This is the case of [Komorowski–Lebowitz–Olla–Simon, §6](https://arxiv.org/pdf/2212.00093) with a free driven end, no bath there and positive flips. We use the stable Hamiltonian force as in the former source.

The main advance here is a first-order replacement on the **actual driven periodic laws**, without assuming convergence of their second moments. A low-probability kinetic tail can invalidate ordinary moment replacement. For a fixed nonzero harmonic, however, the high-energy contribution to the *signed first response* of neighboring velocities vanishes. An explicit one-site angle for a quartic potential makes the cancellation quantitative. This does not prove that the high-energy contribution to the temperature itself vanishes.

## Statement and common conventions

Write \(\epsilon=n^{-1/2}\), \(\nu_n\) for the joint probability of uniform phase \(t\) modulo \(\theta\) and the stationary periodic state, and abbreviate \(F=F(t/\theta)\). Use the fixed-size stationary identities, finite moments and flip entropy estimate in [fixed-size periodic moments](FIXED_SIZE_PERIODIC_MOMENTS.md) and [periodic entropy inequality](PERIODIC_ENTROPY_INEQUALITY.md). The forcing is bounded, real and mean zero. All single-harmonic conclusions below hold for bounded measurable \(F\); for the conclusion about total work we take \(F\) continuous (in particular the smooth source waveform), or give a separate sufficient phase condition below. Let
\[
 r_j=q_j-q_{j-1},\quad e_j=(p_j^2+kq_j^2)/2+V(r_j),\quad r_0=0,\qquad
 P_n=\epsilon\nu_n(Fp_0).
\]
The choice of which endpoint owns a bond is just for the estimates. Define
\[
 D(r)=1+\sup_n \nu_n\sum_{j=0}^{\min(r,n)}e_j.
\]
The extra hypothesis is
\[
 D(r)<\infty\ \text{for every finite integer }r,\qquad D(r)=o(r^2).\tag{H}
\]
Uniform one-site mean energies imply (H); (H) even allows superlinear growth of the prefix bound. These are **expectation** bounds. Tightness of total energy divided by n is not (H). No uniform integrability at any site is assumed.

Every subsequential right-window limit is uniform phase times \(\int\mu_T^+\,\kappa(dT)\), the unforced free-half-line Gibbs mixture. For nontrivial forcing there is no atom at zero. Along that subsequence, for \(s\ne0,\ \omega=2\pi s/\theta,\ \ell_n(g)=\epsilon^{-1}\nu_n(e^{i\omega t}g)\),
\[
 \lim_n\ell_n(p_0)=\widehat F_{-s}\int T^{-1}
 \mu_T^+\!\left[p_0(-i\omega-L)^{-1}p_0\right]\kappa(dT),\tag{1}
\]
where \(L=A-B\) is the unforced half-line generator. Here \(\widehat F_s\) denotes the coefficient of \(e^{2\pi i s t/\theta}\). Under the stated waveform condition,
\[
 nP_n\ \longrightarrow\ \int W(T)\,\kappa(dT),\qquad
 \lim_{m\to\infty}\liminf_n n\sum_{j=0}^m\sigma_j\ \ge\
 \int \frac{W(T)}{T}\,\kappa(dT).\tag{2}
\]
The entropy inequality in (2) holds already for the bounded measurable waveform. The work \(W\) is the equilibrium phase-autocorrelation formula of the original question. A pure Gibbs trace at \(T_b>0\) gives \(W(T_b)\); neither purity, nor (H), nor convergence of the measured kinetic temperature to the mixture mean, nor the bulk hydrodynamic law is deduced here.

In finite volume write \(A_j=p_j\partial_{q_j}-U_j\partial_{p_j}\) with \(U_j=\partial_{q_j}\sum_i e_i\), \(A=\sum_j A_j\), \(B=\gamma\sum_{j<n}(I-R_j)\), and \(D_b=\lambda(T_\ell\partial_{p_n}^2-p_n\partial_{p_n})\), where \(R_j\) reverses sign \(j\). The generator is \(\partial_t+A-B+D_b+\epsilon F\partial_{p_0}\). Put \(\mathcal R=\prod_{j<n}R_j\). The entropy estimates give
\[
 \sum_j\sigma_j\le P_n/T_\ell,\qquad nP_n\le
 \frac{\|F\|_\infty^2}{2\gamma T_\ell}\nu_n p_0^2,\qquad
 |\ell_n(Bh)|^2\le n\Big(\sum_{j\in I}\sigma_j\Big)\nu_n\Gamma_I(h),
 \quad\Gamma_I(h)=\frac\gamma2\sum_{j\in I}|h-R_jh|^2,\tag{3}
\]
where \(I\) contains all active flips of \(h\). The last inequality also holds for phase-dependent tests with or without the phase harmonic. In particular if \(h\) is odd under any product of the flipped signs,
\[
 |\ell_n(h)|\le C\sqrt{\nu_n|h|^2}.\tag{4}
\]
Indeed in the Gibbs reference space the Hellinger square of the density and its reversal is bounded by the sum of individual Hellinger squares by simultaneous parity decomposition. Split the density difference into the product of the sum and difference of square roots, and use Cauchy–Schwarz; \(|h|^2\) is invariant under this reversal. The constant is uniform in the subset and in the harmonic. This argument only uses (H) at the endpoint.

## A. Removing the high-energy tail of the signed response

### A1. An energy with slowly varying weights

For integer \(M\ge 4\), write
\[
 w_j=1\quad(j\le M),\qquad w_j=(M/j)^3\quad(j>M),\qquad E=1+\sum_{j=0}^n w_je_j,\qquad C_M=\sup_n\nu_n E.
\]
Then \(C_M=o(M^2)\). The tail beyond any \(J\ge M\) tends to zero in first mean uniformly in n for fixed M, by the dyadic bound \(\sum_{\ell\ge0}(M/(2^\ell J))^3D(2^{\ell+1}J)\). Direct differentiation gives
\[
 A_j E=(w_j-w_{j+1})p_j V'(r_{j+1})\quad(j<n),\qquad A_n E=0,\qquad
 |AE|\le C E^{5/4}/M .\tag{5}
\]
In particular \(A_iE=0\) for \(i<M\). To see the final bound, use \(w_j-w_{j+1}\le(C/M)w_{j+1}^{5/4}\), the linear and cubic parts of the force, and \(\sum d_j^{5/4}\le(\sum d_j)^{5/4}\) for \(d_j=w_je_j\). The exact last-site identity is important: \(AE\) is odd under \(\mathcal R\), even though the bath momentum is not reversed.

### A2. A small-stretch estimate

If \(1\le j<M\) and \(0<t_*<1\), then
\[
 \nu_n\!\left[(p_j-p_{j-1})^2{\bf1}_{|r_j|\le t_* E^{1/4}}\right]\le C t_* C_M,\qquad n>M+1.\tag{6}
\]
Let \(v=p_j-p_{j-1},\ d=E^{1/4},\ x=r_j/d\). Take a bounded smooth nondecreasing \(\beta\) equal to the identity on \([-1,1]\) and constant on each exterior half-line beyond \([-2,2]\), and \(\beta_{t_*}(x)=t_*\beta(x/t_*)\). Test stationarity with \(G=d\beta_{t_*}(x)v\). The Hamiltonian term is
\[
 AG=\beta_{t_*}'(x)v^2+
 (\beta_{t_*}(x)-x\beta_{t_*}'(x))v\,Ad+
 d\beta_{t_*}(x)Av .
\]
Both error terms are bounded by \(Ct_* E\) since \(|Ad|\le C E^{1/2}/M,\ |Av|\le C E^{3/4}\). The flip term is \(-2\gamma G\). The drive and bath terms are also \(O(t_*E)\): differentiating \(d\beta_{t_*}(x)\) with respect to E once or twice gives bounds \(Ct_* E^{1/4-a}\) for derivative order \(a=1,2\), since \(|x^2\beta_{t_*}''(x)|\le Ct_*\). Use \(\partial_{p_n}E=w_np_n,\ \partial_{p_n}^2 E=w_n,\ w_np_n^2\le2E\) and \(\partial_{p_0}E=p_0\). This proves (6).

### A3. A completed test at one site

Fix \(i\) with \(i+1<M\), write \(m_i\) for the arithmetic mean of the positions of its neighbors (only \(q_1\) for \(i=0\)), and put \(z=q_i-m_i,\ b=(q_{i+1}-q_{i-1})/2\) in the interior, \(b=0\) at 0. Write \(v=Az=p_i-\bar p_i,\ v_b=Ab\), where \(\bar p_i\) is the mean neighbor momentum. With \((c,d_*)=(1,0)\) at 0 and \((2,6)\) elsewhere,
\[
 U_i=k m_i+z y,\qquad y=k+c+c z^2+d_* b^2.
\]
For \(0<\delta<1\) let \(a=\delta\sqrt E,\ Y=y+a,\ D_*=Y^2+2c p_i^2,\ C_*=Y/D_*,\ B_*=a C_*\). Define
\[
 h=-\frac{1}{\sqrt{2c}}\arctan\frac{\sqrt{2c}\,p_i}{Y},\qquad
 H=A_i h=z(1-B_*)+k m_i C_* .\tag{7}
\]
Indeed \(A_iY=2c z p_i\) by (5), giving the identity directly. The arctangent stays on a single branch since \(Y>0\). Neither \(h\) nor \(H\) has any sign dependence except that \(h\) is odd at i.

Take \(\chi=\chi_R(E)\) a smooth cutoff vanishing for \(E\le R\), equal to one for \(E\ge2R\), \(0\le\chi\le1\), with \(|\chi^{(a)}|\le C_a E^{-a}\) for \(a=1,2\). Use the complex test
\[
 g=i\omega\chi h-\chi H,\qquad
 (i\omega+A-B)g=(-\omega^2-2\gamma i\omega)\chi h+
 i\omega[A(\chi h)-\chi H]-A(\chi H).\tag{8}
\]
The first two terms are odd at i because \(A_i\chi=0\). The last term is odd under \(\mathcal R\): \(A_n(\chi H)=0\) exactly when \(n>M+1\), by (5) and the support of the local arguments. Thus every displayed residual can use (4), with no cost growing in the volume. The terms \(D_b g\) and \(\epsilon F\partial_{p_0}g\) are handled separately.

At fixed \(\delta\), using \(Y\ge\delta\sqrt E\) gives
\[
 |h|\le C,\quad |H|\le C E^{1/4}+C_\delta,\quad
 |A(\chi h)-\chi H|\le C_\delta E^{1/4}{\bf1}_{E\ge R}.
\]
For example \(|Ay|\le C E^{3/4},\ |A p_i|\le CE^{3/4},\ |Aa|\le Ca E^{1/4}/M\). Here and below constants depending on the harmonic are harmless. Differentiating \(g\) with respect to the E argument alone gives \(|\partial_E^a g|\le C_{\delta,\omega} E^{1/4-a}\) for \(a=1,2\), since the normalized rational functions in (7) have uniformly bounded scaled derivatives. The direct drive derivative as well as its derivative through E satisfy \(|\partial_{p_0}g|\le C_{\delta,\omega} R^{-1/4}\). Hence
\[
 |\ell_n(D_b g)|\le C_{\delta,\omega}\sqrt n\,w_n(1+\nu_n p_n^2)\longrightarrow0 .
\]
One can use the bath identity \(\nu_np_n^2=T_\ell+P_n/\lambda\), or \(w_n=O_M(n^{-3})\) and (H). By (4) both terms preceding \(-A(\chi H)\) in (8) tend to zero in the order \(n\to\infty\) then \(R\to\infty\) with \(\delta,M\) fixed: their squared magnitudes are bounded by \(C_{\delta,\omega} E^{1/2}{\bf1}_{E\ge R}\) whose mean is at most \(C_{\delta,\omega} C_M/\sqrt R\).

### A4. The derivative that survives

We show that \(-A(\chi H)\) in (8) can be replaced by \(-\chi v\) up to a controlled error. The pinning correction obeys
\[
 |A(k m_i C_*)|\le C_\delta(1+E^{1/4}),
\]
because \(|C_*|\le C_\delta E^{-1/2}\), \(|AC_*|\le C_\delta E^{-1/4}\) and \(|m_i|+|\bar p_i|\le C\sqrt E\). Also
\[
 |H A\chi|\le \left(C\sqrt E/M+C_\delta E^{1/4}/M\right){\bf1}_{E\ge R}.
\]
The only delicate term is \(A(zB_*)\). For \(0<u<1\) the bound is
\[
 |A(zB_*)|\le C{\bf1}_{y\le u\sqrt E}(|v|+|v_b|)
      +C(\delta/u+\delta+1/M)\sqrt E+C_\delta E^{1/4}.\tag{9}
\]
Here are the separate derivatives. We have \(0\le B_*\le a/Y\le1\),
\(|\partial_y B_*|+|\partial_{p_i}B_*|\le C a/Y^2,\ |\partial_a B_*|\le C/Y\), taking \(y,p_i,a\) as independent arguments. The terms \(vB_*\) and \(z(\partial_y B_*)Ay\) cost \(C(a/Y)(|v|+|v_b|)\), since \(|Ay|\le C(|z|+|b|)(|v|+|v_b|)\). On \(y>u\sqrt E\), \(a/Y\le\delta/u\). In \(z(\partial_{p_i}B_*)A p_i\) the cubic part is bounded by \(C a z^2y/Y^2\le C\delta\sqrt E\), and the remaining part by \(C_\delta E^{1/4}\). The \(a\)-derivative costs at most \(C\sqrt E/M\) by (5).

On the indicated small-y event, each bond incident to i has stretch at most \(C\sqrt u E^{1/4}\). Both \(v\) and \(v_b\) are linear combinations of the corresponding velocity differences. Equation (6) bounds the squared \(L^2(\nu_n)\) norm of the first term in (9) by \(C\sqrt u C_M\) for sufficiently small u. All errors in \(A(\chi H)-\chi v\) are globally odd under \(\mathcal R\), so no parity estimate for an absolute-value majorant is being used. Combining (4), (8), (9) and stationarity gives
\[
 \limsup_{R\to\infty}\limsup_{n\to\infty}|\ell_n(\chi_R(E)(p_i-\bar p_i))|
 \le C\sqrt{C_M}\,[u^{1/4}+\delta/u+\delta+1/M].
\]
The left side does not depend on \(\delta,u\). Send \(\delta\downarrow0\), then \(u\downarrow0\), after the indicated limits. This gives the bound \(C\sqrt{C_M}/M\).

### A5. Averaging, low-energy remainder and order of limits

For fixed \(m<M-2\), \(p_0-m^{-1}\sum_{j=0}^{m-1}p_j\) is a linear combination of \(p_i-\bar p_i,\ 0\le i\le m-2\), with sum of absolute coefficients \(O(m^2)\): start with \(p_0-p_1\) and use \(p_i-p_{i+1}=(p_{i-1}-p_i)+2(p_i-\bar p_i)\). Since the cutoff is the same for all sites, (3) applied to \(\chi_R(E)\sum_{j<m}p_j/(2\gamma m)\) gives
\[
 \limsup_{R\to\infty}\limsup_{n\to\infty}|\ell_n(\chi_R(E)p_0)|
 \le C m^2\sqrt{C_M}/M+C\sqrt{D(m)}/m.\tag{10}
\]
Choose m large, then M sufficiently large at fixed m; the right side is arbitrarily small by (H).

For fixed M,R, \((1-\chi_R(E))p_0\) is bounded and odd. Its version using only \(j\le J\) in E approximates it uniformly in n in the norm for (4), as \(J\to\infty\): where the cutoffs differ \(p_0^2\le4R\), and their difference squared is at most \(C\sum_{j>J}w_j e_j/R\). The weighted tail tends to zero by A1. This argument also works in the limiting mixture by Fatou. Thus if \(\tau_s\) is the limiting odd or sign-centered response on bounded cylinders, extended continuously in limiting \(L^2\), then
\[
 \ell_n((1-\chi_R(E))p_0)\ \longrightarrow\ 
 \tau_s((1-\chi_R(E_\infty))p_0).
\]
The right side tends to \(\tau_s(p_0)\) as \(R\to\infty\) for every fixed M, by square integrability in the limit law and \(E_\infty<\infty\) almost surely. Equation (10), sending M to infinity at fixed m and then m to infinity, proves \(\ell_n(p_0)\to\tau_s(p_0)\) without any uniform integrability of the driven \(p_0^2\).

## B. Weak local limit under the prefix assumption

The fixed-window argument in the companion local-equilibrium note uses uniform one-site means only at its final half-line uniqueness step. We supply the details for (H). Each fixed window is tight. The exterior cubic force in the stationarity test with a compact cylinder is uniformly integrable by the fourth stretch moment, so the limiting joint law is stationary for the unforced formal half-line generator with the phase. Each fixed flip becomes a symmetry by (3). Project the stationary equation onto functions even in every sign; Hamiltonian terms vanish, leaving independence of the uniform phase. Project onto functions odd in exactly sign j; the only surviving term is \(A_j\). The individual equations \(\int A_jg=0\) follow for all compact cylinders by parity.

For a pair of adjacent sites, disintegrate over the exterior. Stationarity for each individual field extends to its local deterministic flow with the other sites fixed, by the compact-test transport equation and conservation of the conditional energy. Commuting the two fields at fixed exterior gives stationarity for
\[
 [A_j,A_{j+1}]=V''(r_{j+1})(p_j\partial_{p_{j+1}}-p_{j+1}\partial_{p_j}).
\]
Since \(V''>0\), division inside the test is allowed, giving adjacent rotation invariance. This disintegration avoids an exterior force squared. Thus conditional on positions the momentum law is spherically invariant in all finite dimensions. In particular it is a mixture of independent centered Gaussians with common variance T: conditional on a radius in dimension N the directions are uniform and can be sampled by normalizing independent standard normals. Squared radii divided by N are tight by the common finite second moment, also conditionally almost surely, and a subsequence of the radii with the normalized-normal representation gives the Gaussian mixture in each fixed number of coordinates. T is recovered almost surely by the limiting empirical mean square in any infinite tail. This label is unchanged under each one-site flow.

At positive T, disintegrate the \(A_j\) identities further over T and use Gaussian integration by parts to obtain \(\int (T\partial_{q_j}\varphi-U_j\varphi)=0\). For example, first use a compact odd momentum test times the position test. Conditional on the exterior of a block, the logarithmic derivative identities give its Gibbs density by multiplying the measure by the compensating Boltzmann factor. At \(T=0\), every \(U_i=0\). A nonzero \(q_0\) then forces monotone growth of the same sign and \(|r_j|^3+|r_j|\ge kj |q_0|\) by the force recurrence. This would give prefix energy of order at least \(r^{7/3}\) on any event with \(|q_0|\) bounded below, impossible by (H) and Fatou. The remaining zero-temperature state is the origin.

### Conditional Gibbs uniqueness with polynomial prefix moments

At positive T compare the limiting position law with the canonical free half-line law at the same T. Work first on \(1/K\le T\le K\) with the original mixing weight. For each L sample an exterior position \(q_L\) from each law, conditionally on T, and couple their conditional positions \(q_0,\ldots,q_{L-1}\). The two endpoints may be ordered for this coupling. For a right neighbor \(x\), the conditional law of \(q_j=u\) in the inward recursion from \(j=L-1\) down to 0 has density proportional to
\[
 \rho_j(u)e^{-V(x-u)/T},
\]
where \(\rho_j\) is the pinned partition density of the prefix through j. This is log-concave in u by marginalization of a log-concave density ([Prékopa, 1973, Theorem 6](https://rutcor.rutgers.edu/Prekopa/pdf/SCIENT2.pdf)). As x increases, u is stochastically increasing by the increasing likelihood ratio from convexity of V. So is \(x-u\), by the same argument using log-concavity of \(\rho_j\) in the density \(\rho_j(x-v)e^{-V(v)/T}\) of \(v=x-u\). Coupling by equal quantiles therefore yields coordinate differences \(0\le d_0\le d_1\le\cdots\le d_L\), where \(d_i=q_i^+-q_i^-\) in endpoint order. The coupling preserves each original marginal when unsorted.

Static force balance in the conditional prefix gives, for \(1\le j\le L\),
\[
 k\sum_{i<j}\mathbb E d_i=\mathbb E[V'(r_j^+)-V'(r_j^-)] .
\]
Expectations include the endpoints, temperatures restricted as above, and the coupling. For fixed i, summing this identity in j gives
\[
 c_k(L-i)^2\mathbb E d_i
 \le C\sum_{j\le L}\mathbb E(1+|r_j^+|^3+|r_j^-|^3)
 \le C_K\big(L+L^{1/4}[D(L)+C_KL]^{3/4}\big)=o(L^2).
\]
The canonical stretches have a uniform fourth moment on the specified compact temperature interval, for instance by the isolated-bond domination in the companion Gibbs estimates. This proves equality of every local marginal, jointly with the restricted T, by testing bounded Lipschitz functions. Exhaust positive T. We obtain the asserted free-half-line mixture \(\bar\mu=\int\mu_T^+\kappa(dT)\), with \(\int T\,d\kappa\le \liminf_n\nu_n p_0^2<\infty\). In particular the empirical variance is a measurable label of the local infinite configuration, not necessarily a deterministic boundary trace.

## C. Identifying the first-order response using bounded cylinders

### C1. A sign-centered distribution and the entropy budget

On the half-line let \(\Pi\) denote averaging all momentum signs, \(Q=I-\Pi\). In Gibbs \(L^2\), \(B\) acts by \(2\gamma |I|\) on the Walsh component odd exactly at the sites of a finite set I. This follows first on local functions and extends by orthogonal decomposition, since these are dense. In particular \(B^{-1}\) is bounded on Q and preserves finite sign support. Fix a subsequence giving the local law above. Extract further so the scalar limits on countably many bounded continuous sign-centered cylinders and all nonzero harmonics exist, as well as each fixed boundary-block entropy liminf under consideration. For any fixed block, (3) used on \(B^{-1}f_s\) with \(\Pi f_s=0\), summed as tests \(\sum_s e^{i\omega_s t}B^{-1}f_s\) for finitely many s, gives
\[
 \left|\sum_s\tau_s(f_s)\right|^2
 \le C_{\rm end}\sum_s\|B^{-1/2}f_s\|_{L^2(\bar\mu)}^2,\qquad
 \tau_s(f)=\lim_n\ell_n(f)
 \quad(\Pi f=0).\tag{11}
\]
Here \(C_{\rm end}\) can be any common upper bound for the limiting scaled entropy of the relevant fixed blocks. The norm limit uses local convergence, sign symmetry and independence of phase; \(\int\Gamma_I(h)=\int\bar h Bh\). The estimate extends the scalar convergence to all bounded continuous sign-centered cylinders by local approximation, and defines \(\tau_s\) on \(Q L^2(\bar\mu)\). In bilinear notation it is represented by a vector \(\eta_s\in Q L^2(\bar\mu)\) with
\[
 \tau_s(f)=\bar\mu(\eta_s f),\qquad
 \sum_s\|B^{1/2}\eta_s\|_{L^2(\bar\mu)}^2\le C_{\rm end}.\tag{12}
\]
This is just Hilbert duality in (11); the countable test class can be chosen dense on each finite set of coordinates and closed under sign projections. On a subsequence where each fixed block has a limit, take \(C_{\rm end}\) to be their increasing supremum. For the iterated liminf in (2), choose a diagonal subsequence approaching that liminf with growing blocks and then extract fixed-block limits; each such limit is bounded above by the diagonal limit.

### C2. The exterior guard and passage through the stationary equation

A separate localized bound is useful. At each fixed nonbath j and each finite \(K\),
\[
 \lim_{R\to\infty}\sup_{n>j+1}
 \nu_n[p_j^2\,{\bf1}_{|q_j|\le K,\ |p_j|>R}]=0.\tag{13}
\]
Take a bounded smooth nondecreasing \(\beta\) with \(\beta'=1\) on \([-K,K]\) and a smooth even high-momentum cutoff \(\psi_R\), zero for \(|p|\le R\) and one for \(|p|\ge2R\). Use stationarity on \(\beta(q_j)p_j\psi_R(p_j)\). The positive term \(\beta'(q_j)p_j^2\psi_R\) has expectation bounded by \(C_K\nu_n[{\bf1}_{|p_j|\ge R}(|U_j|+|p_j|+1)]\) because \(|p\psi_R'|\le C\). This tends to zero uniformly by the \(4/3\) moment of \(U_j\), the second moment of \(p_j\), and Markov's inequality. This does not give UI away from fixed bounded positions.

For a compact smooth cylinder f on sites \(0,\ldots,J\), put \(f_K=f\,\rho(q_{J+1}/K)\) with smooth compact \(\rho=1\) near zero. Let \(L=A-B\), \(h=(i\omega+L)f_K\), and
\[
 G=f_K-\frac{\Pi h}{i\omega},\qquad
 (i\omega+L)G=Qh-\frac{A\Pi h}{i\omega}=:\mathcal D_s f_K,\qquad \Pi\mathcal D_s f_K=0.\tag{14}
\]
Indeed \(A\Pi h\) is sign-centered. The guard guarantees boundedness of \(G,\partial_{p_0}G\): the only exterior momentum in h comes from the derivative of the guard and has zero sign average, and no exterior force beyond \(J+1\) occurs. The residual \(\mathcal D_s f_K\) grows at most linearly in \(p_{J+1}\), with bounded coefficients supported in bounded \(q_{J+1}\); (13) suffices to pass its signed limit. More explicitly truncate \(p_{J+1}\) by an even cutoff and apply (3) with the inverse flip operator on the fixed finite sign support. The squared test errors in all reflected laws are controlled by (13), since the compact-position and large-momentum conditions are sign invariant. Thus the limiting stationary identity holds for these residuals. For bounded measurable F in the drive term, approximate in phase \(L^1\) using the uniform phase marginal and boundedness of the tested derivative.

The identity must hold after conditioning on T. To justify this, one convenient family of remote labels is
\[
 Y_m=\frac1m\sum_{j=J+4}^{J+m+3}
       e^{-p_j^2}\rho_*(q_{j-1},q_j,q_{j+1}),
\]
where \(\rho_*\) is a smooth compact position cutoff, \(0\le\rho_*\le1\). Multiply G by any smooth bounded function of one or finitely many such labels, with bounded first derivatives. They are independent of the tested signs, individually sign invariant, and disjoint from the support of G. At fixed m their direct drive and bath derivatives vanish for large n. The extra term \(\ell_n(G A\Phi(Y_m))\) has modulus at most
\[
 C_{G,\Phi,\rho_*}\frac{\sqrt{m+D(J+m+5)}}m .
\]
In fact \(A\Phi\) is a sum of components odd at one remote sign each, with all other remote signs even. Their coefficients before division by m are bounded by \(C(1+|p_j|)\) at the corresponding sign: position cutoffs bound the force in the differentiated momentum factor, and each sign appears in at most three adjacent terms. Apply (3) with the flips restricted to those remote signs and test \(G A\Phi/(2\gamma)\); the active remote operator on this test is exactly \(G A\Phi\). The same symmetrization proof applies to the restricted operator, independently of flips elsewhere. This estimate vanishes as \(m\to\infty\) by (H).

Under the limiting mixture first take \(n\to\infty\) at fixed m in the other terms. To see explicitly that the labels separate T without needing spatial mixing, take a sequence of cutoffs \(\rho_*\uparrow1\). For any fixed positive T the uniform second moment of canonical positions makes the \(L^2(\mu_T^+)\) error between the cut and uncut averages tend to zero uniformly in m, also at \(T=0\), and by dominated convergence in the mixture. With no cutoff the averages converge to \(a(T)=(1+2T)^{-1/2}\) by independent Gaussian momenta, including \(a(0)=1\). Thus at fixed cutoff let m increase to make the derivative error vanish, controlling the limiting equation by the uniform cutoff error, then increase the cutoff. For the integrable product of \(\eta_s\) and the residual use boundedness of the label tests and truncation of that product. Since \(a(T)\) separates temperatures, this proves the identity on almost every fiber:
\[
 \mu_T^+(\eta_s\,\mathcal D_s f_K)
   =-\widehat F_{-s}\mu_T^+(\partial_{p_0} f_K).\tag{15}
\]
Here \(\partial_{p_0}\Pi h\) integrates to zero by sign symmetry. The vectors in (12) restrict to the fibers with finite norms almost everywhere because T is a sign-invariant configuration variable. The same is true for \(B^{1/2}\) by its sign decomposition. Use a countable set of rational compact approximants, integer K and all harmonics, then let \(K\to\infty\) **on a fixed fiber**, where all polynomial moments are finite. Dominated convergence applies to both sides including the derivatives of the guard. This gives (15) for f alone. Compact approximation up to two derivatives and local Gibbs moments permit every smooth compact cylinder f. At \(T=0\) the residual is sign-centered and vanishes at the origin, while \(f=p_0\) times a compact cutoff equal to one near the origin has derivative one there. A nonzero Fourier coefficient therefore excludes a zero-temperature atom.

### C3. From the sign-centered equation to the equilibrium resolvent

Fix a positive-temperature fiber and a nonzero s, suppressing T. For smooth local functions with polynomially bounded derivatives define
\[
 \ell(f)=\mu\!\left[\eta_s\left(Qf-\frac{A\Pi f}{i\omega}\right)\right].
\]
The equation (15) extends to this class by radial cutoffs at fixed T. It states
\[
 \ell((i\omega+L)f)=-b(f),\qquad b(f)=\widehat F_{-s}\mu(p_0 f)/T.
\]
If \(r(f)=\ell(\mathcal R f)\), \(d=\ell-r\), \(s_*(f)=r(-B f)\), then reversal and \(b(\mathcal R f)=-b(f)\) give
\[
 r((-i\omega+L)f)=-b(f)+2s_*(f),\qquad
 -2i\omega\ell(f)=2s_*(f)+d((-i\omega+L)f).
\]
The \(\Pi\) terms cancel in d, so \(|d(f)|\le2\|\eta_s\|\,\|f\|\); also \(|s_*(f)|\le\|B^{1/2}\eta_s\|\,\|B^{1/2}f\|\). In particular \(\ell\) is continuous in the graph of L by \(\|B^{1/2} f\|^2=-\mathrm{Re}\langle f,Lf\rangle\). This step does not assume that \(A\Pi\) is controlled by that graph.

Use the companion equilibrium proofs in CYLINDER_CORE.md and BOUNDARY_RESPONSE.md: compact smooth cylinders are a core for \(L,L^2\), and the imaginary-axis resolvent at \(\omega\ne0\) exists. The two equations extend to \(D(L^2)\). For \(f\in D(L^2)\) apply them to \(P_v f\) and integrate \(0\le v\le v_0=\pi/(2|\omega|)\). The derivatives of \(\ell(P_v f)\), \(r(P_v f)\) equal respectively \(-i\omega\ell(P_v f)-b(P_v f)\), \(i\omega r(P_v f)-b(P_v f)+2s_*(P_v f)\). At \(v_0\) the two homogeneous phase factors are opposite. The difference of the evolved functionals is bounded by the d estimate, and the inhomogeneous integrals by contraction, the b estimate and \(\int_0^{v_0}\|B^{1/2}P_v f\|^2dv\le\|f\|^2/2\). Since \(r(f)=\ell(f)-d(f)\), this gives \(|\ell(f)|\le C_{T,s}\|f\|\). Consequently (15) in its form for \(\ell\) extends to \(D(L)\), and
\[
 \ell(f)=\frac{\widehat F_{-s}}{T}\mu[p_0(-i\omega-L)^{-1} f].
\]
On Q this functional coincides with \(\eta_s\), since compact Q cylinders are dense there. In bilinear notation \(\eta_s=Q(\widehat F_{-s}(-i\omega-L^*)^{-1}p_0/T)\). Apply A5 to \(p_0\) to conclude (1). Formula (12), using the real part of the resolvent identity for the \(B^{1/2}\) norm on each fiber, yields the entropy inequality in (2). Explicitly
\[
 \|B^{1/2}\eta_s\|_T^2
 =\frac{|\widehat F_s|^2}{T^2}\operatorname{Re}\mu_T^+[p_0(-i\omega-L)^{-1}p_0].
\]
Summing both signs of s is the phase-autocorrelation formula for \(W(T)/T\).

### C4. Waveform and the extent of the result

For a continuous real F take Fejér trigonometric polynomials with the same zero mean. The scaled microscopic work error is at most \(C\|F-F_{\rm Fej}\|_\infty\) by (4) and (H), with the actual periodic law held fixed. The limiting frequency sum converges to \(\int W\,d\kappa\): the absolute value of the normalized momentum resolvent pairing is bounded by \(1/(2\gamma)\), from the entropy form and the sign eigenvalue \(2\gamma\) of \(p_0\), and \(\sum_s|\widehat F_s|^2<\infty\). Equivalently one can use the companion absolutely convergent time-autocorrelation formula. This proves (2) for continuous F. For bounded measurable F the same proof works if the phase densities \(t\mapsto\nu_n(p_0^2\mid t)\) are uniformly integrable in \(dt/\theta\), since the uniformly bounded Fejér approximants converge in phase measure. This last phase condition is unnecessary for the fixed harmonics or for continuous F. The argument here does not presume it for arbitrary measurable F.

The entropy bound and \(n\sum_j\sigma_j\le nP_n/T_\ell\) also imply \(\int W(T)/T\,d\kappa\le\int W(T)\,d\kappa/T_\ell\) whenever the work conclusion holds. Thus if the trace is pure and the forcing nonzero, \(T_b\ge T_\ell\). No identification of the kinetic profile at the endpoint follows merely from the weak trace.

## D. Short finite-size lower bound under only two-site control

For completeness, the root's separate two-site criterion does not use (H). Suppose \(\sup_n\nu_n(p_0^2+p_1^2+q_0^2+q_1^2)<\infty\) in the inward convention. Select \(s\ne0\) with \(\widehat F_{-s}\ne0\), and \(h=p_0\rho(p_0/K)\rho(q_0/K)\rho(q_1/K)\) with a smooth even compact cutoff equal to one near zero. Put \(G=h-(i\omega)^{-1}\Pi Ah\). The sign average is \(A_0 h\), a bounded function even in all momenta. For \(n\ge2\),
\[
 (i\omega+L)G=(i\omega-2\gamma)h+p_1\partial_{q_1}h-(i\omega)^{-1}A\Pi Ah.
\]
The first two terms are odd at 0, the last globally odd, with absolute values bounded by \(C_K(1+|p_1|)\); the bath does not act. The drive derivative of \(\Pi Ah\) is bounded and odd at 0. In the unscaled version of (4) the factor is \(C\sqrt{P_n}\) by (3), without a lower power assumption. The pairing \(\nu_n(e^{i\omega t}F\partial_{p_0}h)\) differs from \(\widehat F_{-s}\) by at most \(C\|F\|_\infty/K^2\) by the two-site hypothesis. Choose K first and apply stationarity; \(\epsilon|\widehat F_{-s}|/2\le C_K(1+\epsilon)\sqrt{P_n}\). Together with the upper bound in (3) this gives \(c\le nP_n\le C\) without any trace identification, for nonzero bounded mean-zero forcing.

