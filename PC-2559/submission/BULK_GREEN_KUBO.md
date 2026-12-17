# Bulk Green–Kubo conductivity: existence and nonzero bounds

This note treats the bulk, zero-drive equilibrium problem on expanding periodic chains, taking the thermodynamic limit before integrating the **bulk** time correlation. It does not prove Fourier's law for the driven stationary profiles.

## Uniformly positive Abel regularization on periodic chains

Let \(A_i=p_i\partial_{q_i}-U_i\partial_{p_i}\), where \(U_i=\partial_{q_i}U\) and \(U\) is the potential energy, \(A=\sum_i A_i\), \(S\) the flip generator, \(B=-S\), \(L=A+S\). Write \(r_{i+1}=q_{i+1}-q_i\), \(b_i=V''(r_{i+1})\), and use current \(j_i=-p_iV'(r_{i+1})\), which corresponds to assigning the left bond to the local energy. For total current \(J=\sum_i j_i\) and real \(\lambda>0\), define
\[
 D_{N,\lambda}=\frac{\langle J,(\lambda-L)^{-1}J\rangle}{NT^2}.
\]
All scalar products in this calculation are real Gibbs \(L^2\) products. Uniform convexity in \(q\) supplies uniform polynomial position/force moments at fixed \(T\), and the momenta are independent centered Gaussians. Smooth polynomial-growth formal generator identities can be justified with total-energy cutoffs, which commute with both \(A\) and \(S\).

For a bond set \(h_i=p_i p_{i+1}/b_i\), \(f_i=A_{i+1}h_i-A_i h_i\), \(f=\sum_i f_i\). Each term of \(f_i\) is odd in just one momentum sign, hence \(Bf=2\gamma f\). The exact commutator is
\[
 [A_i,A_{i+1}]=b_i(p_i\partial_{p_{i+1}}-p_{i+1}\partial_{p_i}),\qquad
 [A_i,A_{i+1}]h_i=p_i^2-p_{i+1}^2.
\]
It follows that \(A f_i=p_i^2-p_{i+1}^2+R_i\), with
\[
 R_i=\sum_{k\ne i}A_k A_{i+1}h_i-\sum_{k\ne i+1} A_k A_i h_i.
\]
Each nonzero summand of \(R_i\) is odd in precisely two distinct momentum signs. The first difference telescopes on the torus, so \(BAf=4\gamma Af\). For \(N\) large enough that there are no periodic-identification edge coincidences, Hamiltonian integration by parts and momentum parities give
\[
 \langle J,f_i\rangle=-\langle A_{i+1}j_i,h_i\rangle+\langle A_i j_{i+1},h_i\rangle
 = \langle b_i p_i p_{i+1},h_i\rangle = T^2 .
\]
The terms with currents at other sites vanish by parity, and \(j_{i+1}\) itself does not depend on site \(i\).

Define \(K=\lambda+B\) and \(u=(\lambda-L)^{-1}J\), so that
\(\langle J,u\rangle=\|K^{1/2}u\|^2\).
Testing with \(f\) and applying weighted Cauchy–Schwarz, using \(\langle f,Af\rangle=0\), yields
\[
 D_{N,\lambda}\ge
 \frac{T^2}{(\lambda+2\gamma)\|f\|^2/N+\|Af\|^2/[N(\lambda+4\gamma)]}.
\]
Both \(f_i\) and \(R_i\) have support in sites \(i-1,\ldots,i+2\) and have zero mean given the positions. Nonoverlapping momentum supports therefore have zero covariance; Cauchy–Schwarz for the finitely many overlaps bounds \(\|\sum_i g_i\|^2/N\le 7\,\mathbb E[g_0^2]\) for either local family. These moments are bounded uniformly on each compact \(I\subset(0,\infty)\) by strong log-concavity (position linear tilts have sub-Gaussian centered bound \(e^{s^2 T/(2k)}\)), Gaussian momenta, and \(b_i\ge1\). All coefficients in the rational derivatives in \(h_i\) are bounded by polynomials. Thus the displayed lower bound is bounded away from zero on \(I\) and \(0<\lambda\le1\). From \(BJ=2\gamma J\), the identity for \(\langle J,u\rangle\) also gives
\[
 D_{N,\lambda}\le
 \frac{\|J\|^2}{NT^2(\lambda+2\gamma)}
 =\frac{\mathbb E[V'(r)^2]}{T(\lambda+2\gamma)}.
\]

## Absolute integrability for odd observables and the order of limits

Global momentum reversal \(\mathcal R\) gives \(\mathcal R P_t \mathcal R=P_t^*\), for \(P_t=e^{tL}\). If \(g\) is odd under \(\mathcal R\), the correlation \(C_g(2t)=\langle g,P_{2t}g\rangle\) is exactly \(\|(P_tg)_{\rm odd}\|^2-\|(P_tg)_{\rm even}\|^2\). The flip gap in the odd sector and the contraction energy inequality imply
\(\int_0^\infty \|(P_tg)_{\rm odd}\|^2\,dt\le \|g\|^2/(4\gamma)\).
The real Laplace transform of \(C_g\) is nonnegative for every positive real Laplace frequency, by dissipativity. Thus the weighted integral of the even term is bounded by the odd term. Sending the exponential weight to one proves
\[
 \int_0^\infty|C_g(t)|\,dt\le \|g\|^2/\gamma .
\]
The bound applies to \(g=J/\sqrt N\) uniformly in \(N\), including the normalized bulk current correlation below.

For clarity, fixed-time thermodynamic convergence here includes summation over space. At a fixed time horizon \([0,t]\), local approximation works uniformly in the periodic volume and site: use a window of radius \(m\) containing the observable, replace the internal polynomial force by the smooth cutoff of CYLINDER_CORE.md at \(R=m^b,\ 0<b<1/2\), and drop the outside edges. For \(j_i\) also use a smooth compact cutoff of its local coordinates at radius \(m^b\); its sup derivative has only polynomial growth in \(m\). The observable cutoff has \(L^2\) error smaller than any inverse power in \(m\) by the sub-Gaussian/Gaussian local tails. The bond force changes have quartic-exponential \(L^2\) tails uniformly in volume by the even log-concave factorization of the bond marginal (valid on the torus as well). The two far-edge derivatives are bounded by the factorial estimate in CYLINDER_CORE.md. Thus \(P_t j_i\) differs from a function of the local window in Gibbs \(L^2\) by \(O_{t,T,K}(m^{-K})\) for any fixed \(K\); use the contraction Duhamel inequality with the uncut equilibrium semigroup. If that window excludes site 0, its expectation against \(j_0\) vanishes exactly because \(p_0\) is centered and independent of all other momenta and of the positions. Taking \(m\) proportional to circular distance gives a summable finite-horizon bound on \(|\langle j_0,P_t j_i\rangle|\), uniformly in the torus. For fixed \(i\) and \(m\), the Gibbs expectation of the truncated computation converges by the transfer operator for the one-dimensional Gibbs law (periodic trace with a positive simple top eigenvalue, then send \(m\to\infty\)); the finite-window response can be integrated against these convergent marginals. These arguments show
\[
 C_{\rm bulk}(t)=\lim_{N\to\infty}\langle J,P_tJ\rangle/N
   =\sum_{i\in\mathbb Z}\langle j_0,P_t^{\mathbb Z}j_i\rangle_T .
\]
Equivalently the infinite dynamics in this formula is obtained by the same local limit. Fatou applied to the uniform finite-chain absolute-integral bound makes \(C_{\rm bulk}\) integrable. At each fixed real \(\lambda>0\), domination by \(\|J\|^2/N\) allows passage to infinite volume after multiplying by \(e^{-\lambda t}\); then \(\lambda\downarrow0\) by absolute integrability. This proves existence and strictly positive upper and lower bounds for \(T^{-2}\int_0^\infty C_{\rm bulk}\), locally uniformly in \(T>0\). This argument does not assert continuity in \(T\) of the final conductivity.

## A strictly positive lower bound independent of temperature

Low temperatures \(0<T\le1\) already follow from the first test: local moments of \(p,q,r\) of order \(m\) are \(O(T^{m/2})\), uniformly in volume. The numerators of every component of \(f_i,R_i\), after differentiating \(1/b_i\) and putting terms over powers of \(b_i\), have total polynomial degree at least two. This follows directly from the quadratic leading order of \(h_i\), from \(A_k\) carrying a coefficient of minimum degree one, and \(b_i\ge1\). Thus both local \(L^2\) norms are \(O(T)\) and the conductivity lower bound is uniform for \(T\le1\).

A different test avoids losing the lower bound at large \(T\). Write the bond endpoints as \(i,j=i+1\), define \(D_0=p_i\partial_{p_j}-p_j\partial_{p_i}\), and set
\[
 H=p_i p_j\left[p_i^6+p_j^6+\frac73(p_i^4p_j^2+p_i^2p_j^4)\right],\qquad
 D_0H=p_i^8-p_j^8.
\]
On each monomial \(H_m\) choose the endpoint \(a\) with larger momentum power (5 or 7) and let \(b\) be the other endpoint, \(\epsilon=+1\) for \(a=i\), \(-1\) otherwise. Temporarily away from \(p_a=0\), put \(X=A_a/p_a\), \(Y=\partial_{p_b}-(p_b/p_a)\partial_{p_a}\). Direct differentiation gives \([X,A_b]=V''Y\), \([X,Y]=0\), so \(\operatorname{ad}_X^3 A_b=6Y\), using \(V''''=6\). Equivalently \(D_0=\epsilon p_a\operatorname{ad}_X^3 A_b/6\). Formal Lebesgue adjoints (not Gibbs adjoints here) give \(X^*g=-A_a(g/p_a)=:Zg\) and \(A_b^*=-A_b\). Because \(D_0\) is divergence free, apply the adjoint identity with a minus sign to \(H_m\). With \(w=\epsilon p_aH_m/6\), this yields a local divergence
\[
 D_0 H_m=A_b\Psi_b + A_a\Psi_a,\qquad
 \Psi_b=Z^3w,\qquad
 \Psi_a=\sum_{s=1}^{3}(-1)^s\binom3s p_a^{-1}Z^{s-1}(-A_b)Z^{3-s}w .
\]
Every \(\Psi\) is polynomial: \(w\) starts with an even power of at least six in \(p_a\); each \(Z\) lowers that exponent by at most two; \(-A_b\) does not lower it. In \(\Psi_a\) the final explicit division has only two \(Z\)'s preceding it. Thus these identities extend across \(p_a=0\). The parities are odd solely in \(p_a\) for \(\Psi_a\), and solely in \(p_b\) for \(\Psi_b\). Summing the monomial contributions yields \(\psi_i,\psi_j\) with \(A_i\psi_i+A_j\psi_j=p_i^8-p_j^8\).

Take \(f_i^{(8)}=\psi_i+\psi_j\). In \(A f_i^{(8)}\), the same-site parts telescope on the torus and the remaining \(R_i^{(8)}\) are odd in two signs, just as for the lower-order test. The support is uniformly finite. To compute \(\langle J,f_i^{(8)}\rangle\), define \(G=e_j+2V(q_{j+1}-q_j)\), with \(e_j=p_j^2/2+kq_j^2/2+V(q_j-q_i)\). Then \(A_iG=j_i,\ A_jG=j_j\). All terms of \(J\) outside these indices vanish by parity. Gibbs integration by parts gives
\[
 \langle J,f_i^{(8)}\rangle=-\langle G,p_i^8-p_j^8\rangle=420\,T^5 ,
\]
the last identity using Gaussian moments \(\mathbb E p^8=105T^4\), \(\mathbb E p^{10}=945T^5\), and independence from all positions. The two divergence identities and both current identities are reproducible in verify_bulk_identities.py.

For \(T\ge1\), the even log-concave bond marginal argument gives \(\mathbb E|r|^m\le C_m T^{m/4}\); position and momentum moments still scale at most \(T^{m/2}\). Assign weights \(1/4\) to stretches and \(1/2\) to positions and momenta in polynomial expressions (expand force into these variables, taking the physical position derivative of stretches into account). \(A_a\) raises the weight by at most \(1/4\): \(p_a\partial_{q_a}\) can differentiate a stretch, and \(U_a\) contains a term of weight \(3/4\). \(Z\) therefore lowers the weight by at least \(1/4\). It follows from the displayed expansion that \(f_i^{(8)}\) has weight at most \(15/4\), \(R_i^{(8)}\) at most 4. Hölder with the moment bounds gives \(\mathbb E[(f_i^{(8)})^2]=O(T^{15/2})\), \(\mathbb E[(R_i^{(8)})^2]=O(T^8)\). The same finite-overlap and weighted Cauchy–Schwarz proof gives
\[
 D_{N,\lambda}\ge
 \frac{(420T^5)^2}{T^2\,C_{k,\gamma}\big(T^{15/2}+T^8\big)}
 \ge c_{k,\gamma}>0\qquad (T\ge1,\ 0<\lambda\le1).
\]
On combining the ranges and taking the already justified limits, the standard bulk \(D(T)\) is bounded below away from zero for all \(T>0\). This says nothing about continuity or uniqueness of a driven temperature profile. The normalization of the flip rate is \(\gamma\) per site, so an odd sign costs \(2\gamma\).

