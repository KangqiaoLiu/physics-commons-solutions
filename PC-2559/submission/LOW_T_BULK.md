# Low-temperature bulk conductivity of the pinned quartic chain

Let \(k>0\) be the pinning stiffness and \(\gamma>0\) the flip rate at each site. For the interaction \(V(x)=x^2/2+x^4/4\), the bulk Green–Kubo conductivity of BULK_GREEN_KUBO.md obeys
\[
 D(T)=\frac{\rho}{4\gamma}
       +\frac{3\rho^2}{\gamma(1+\rho)^2}\,T+O_{k,\gamma}(T^2),
 \qquad
 \rho=\frac{k+2-\sqrt{k(k+4)}}{2}\in(0,1).
 \tag{1}
\]
The quartic interaction increases the conductivity to first order in temperature. At this order the entire change is determined by static equilibrium force fluctuations. The gap from the static symmetric-current estimate has exact order \(T^2\). This is a statement about the equilibrium coefficient, with the bulk limit taken before zero frequency. Identifying this coefficient in the stationary forced chain is a separate problem.

One way to express the linear correction is to vary the spring stiffness \(\alpha\) of the reference harmonic chain while fixing the pinning and flip rate. The harmonic formula [Dhar et al., Eq. (13)](https://arxiv.org/pdf/1009.3212) becomes \(D_{\rm h}(\alpha)=\alpha\rho(k/\alpha)/(4\gamma)\), where \(\rho(x)=(x+2-\sqrt{x(x+4)})/2\). Since \(\mathbb E_{\mathbb Z,T}V''(r_i)=1+6\rho T/(1+\rho)+O(T^2)\) by Section 4, Eq. (1) implies \(D(T)=D_{\rm h}(\mathbb E_{\mathbb Z,T}V''(r_i))+O(T^2)\). Thus the mean curvature predicts the first derivative. The estimate below quantifies the correction to the symmetric-current static bound, a distinct quantity from the harmonic formula evaluated at the mean curvature.

## 1. Symmetric energy current

Use an \(N\)-site periodic chain, \(N\ge5\), with Gibbs expectation \(\mathbb E\) at \(0<T\le1\) and real Gibbs inner product \(\langle\,\cdot\,,\,\cdot\,\rangle\). Write \(r_i=q_i-q_{i-1}\), \(U_i=kq_i+V'(r_i)-V'(r_{i+1})\), \(A_i=p_i\partial_{q_i}-U_i\partial_{p_i}\), \(A=\sum_i A_i\), and \(L=A-B\), where \(-B\) is the independent flip generator. The two total currents
\[
 J=-\sum_i p_i V'(r_{i+1}),\qquad
 J_s=-\tfrac12\sum_i(p_i+p_{i+1})V'(r_{i+1})
\]
differ by \(LG\), where \(G=\frac12\sum_i V(r_{i+1})\) is centered by subtracting its Gibbs mean. For \(\lambda>0\) define the positive semidefinite quadratic form
\[
 \mathcal Q_\lambda(g)=\langle g,(\lambda-L)^{-1}g\rangle.
\]
With \(v=(\lambda-L)^{-1}LG\), the identities \(L^*G=-LG\) and \(\langle LG,G\rangle=0\) imply
\[
 \lambda\|v\|^2\le\mathcal Q_\lambda(LG)=-\lambda\langle v,G\rangle,
 \qquad
 \mathcal Q_\lambda(LG)\le\lambda\|G\|^2 .
\]
The position Gibbs law is \(k/T\)-strongly log-concave. The Brascamp–Lieb inequality gives \(\|G\|^2\le(T/k)\mathbb E|\nabla G|^2\le C_kNT^2\), since \(\mathbb E|r_i|^m\le C_{k,m}T^{m/2}\) for fixed \(m\). This moment bound follows from the same inequality for linear tilts and centering by symmetry. The triangle inequality for \(\sqrt{\mathcal Q_\lambda}\) therefore makes the difference between the two normalized square roots at most \(C_k\sqrt{\lambda}\), uniformly in \(N\). Thus the use of \(J_s\) gives the same bulk coefficient.

## 2. An exact harmonic match in a flip-compatible trial space

Let \(P\) be the cyclic shift \((Pq)_i=q_{i+1}\) and \(K=(k+2)I-P-P^{-1}\) the harmonic stiffness matrix. A superscript \(0\) indicates removal of the quartic term in the Hamiltonian, the local vector fields, and the test functions below. The symmetric harmonic current is
\[
 J_s^0=-\tfrac12 p^{\mathsf T}(P-P^{-1})q,\qquad A^0J_s^0=0.
\]
Indeed, \(P-P^{-1}\) is skew-symmetric and commutes with \(K\).

For each integer \(1\le d<N/2\), introduce
\[
 h_{i,d}=
 \begin{cases}
 p_i p_{i+1}/V''(r_{i+1}),&d=1,\\
 p_i p_{i+d},&d>1,
 \end{cases}
 \qquad
 f_d=\sum_i(A_{i+d}-A_i)h_{i,d}.
\]
Each summand is a sum of functions odd in just one momentum sign. In its Hamiltonian derivative, the part even under every individual flip equals \([A_i,A_{i+d}]h_{i,d}\). This is \(p_i^2-p_{i+1}^2\) for \(d=1\) and zero for \(d>1\), because the two sites then have no common bond. After summation only terms odd in two distinct momenta remain. In particular
\[
 Bf_d=2\gamma f_d,\qquad BAf_d=4\gamma Af_d.
 \tag{2}
\]

In the harmonic chain \(f_d^0=-p^{\mathsf T}(P^d-P^{-d})Kq\). Since \(k+2=\rho+\rho^{-1}\),
\[
 \frac12(P-P^{-1})K^{-1}
 =\frac12\sum_{d\ge1}\rho^d(P^d-P^{-d})
 =\sum_{1\le d<N/2}c_{d,N}(P^d-P^{-d}),
 \qquad
 c_{d,N}=\frac{\rho^d-\rho^{N-d}}{2(1-\rho^N)} .
 \tag{3}
\]
The first equality follows by multiplication by \(K\). Grouping opposite residues modulo \(N\) proves the second. The residues \(0\) and, for even \(N\), \(N/2\) have zero skew part. The coefficients obey \(\sum_d |c_{d,N}|\le\rho/[2(1-\rho)]\). Consequently
\[
 F=\sum_{1\le d<N/2} c_{d,N} f_d
 \quad\text{satisfies}\quad
 F^0=J_s^0,\qquad BF=2\gamma F,\qquad BAF=4\gamma AF .
\]

For the interacting chain,
\[
 \|F-J_s\|+\|AF\|\le C_k\sqrt N\, T^2.
 \tag{4}
\]
To verify the uniformity in this estimate, use \(V''(r)^{-1}-1=-3r^2/(1+3r^2)\) and \(U_i-(Kq)_i=r_i^3-r_{i+1}^3\). Each local difference in \(f_d-f_d^0\), as in \(J_s-J_s^0\), has a numerator of minimum total degree four in \(p,q\), over nonnegative powers of \(1+3r^2\). Applying a local field \(A_j\) does not lower this minimum degree. In \(A f_d-A^0 f_d^0\), the remaining terms from \(A-A^0\) also have degree at least four, and the flip-invariant commutator parts cancel exactly for each bond. Each resulting local term therefore has \(L^2\) norm at most \(C_kT^2\) by Gaussian momentum and sub-Gaussian position moments. This constant is independent of \(d\). The momentum support lies in the union of the radius-one neighborhoods of \(i\) and \(i+d\). At a fixed \(d\), each term has only a bounded number of translates with overlapping momentum supports, independently of \(N,d\). Disjoint momentum supports give zero covariance since the surviving terms have zero conditional mean given the positions. Summation in \(i\) therefore costs a factor \(O(\sqrt N)\). Equation (3) and \(A^0F^0=0\) give (4).

## 3. A bound on the dynamical correction

Set \(M=\lambda+B\), \(u=(\lambda-L)^{-1}J_s\) and \(t=F/(\lambda+2\gamma)\). Since \(\|M^{1/2}u\|^2=\mathcal Q_\lambda(J_s)\), Cauchy–Schwarz and \(BJ_s=2\gamma J_s\) yield the upper bound in
\[
 0\le\frac{\|J_s\|^2}{\lambda+2\gamma}-\mathcal Q_\lambda(J_s)
 \le \frac{\|J_s-F\|^2}{\lambda+2\gamma}
   +\frac{\|AF\|^2}{(\lambda+2\gamma)^2(\lambda+4\gamma)} .
 \tag{5}
\]
The other bound follows by expanding
\(\|M^{1/2}u-M^{-1/2}(M+A)t\|^2\ge0\), using (2) and \(\langle t,At\rangle=0\). These generator calculations are justified by cutoffs in the total Hamiltonian, as in BULK_GREEN_KUBO.md.

After division by \(NT^2\), (4) bounds the right side of (5) by \(C_{k,\gamma} T^2\) uniformly in \(N\) and \(\lambda>0\). Passing first to \(N\to\infty\) and then to \(\lambda\downarrow0\) uses the bulk convergence established in BULK_GREEN_KUBO.md and the uniform current comparison in Section 1. Independence of the momenta yields
\[
 0\le \frac{\mathbb E_{\mathbb Z,T}[(V'(r_0)+V'(r_1))^2]}{8\gamma T}-D(T)
 \le C_{k,\gamma} T^2 .
 \tag{6}
\]
Here the expectation is the infinite-volume Gibbs law. The factor \(8\gamma\) comes from the factor \(1/2\) in the symmetric current and the single-sign decay rate \(2\gamma\).

## 4. Uniform static expansion

In finite volume put \(q=\sqrt T\,Q\), \(X_j=Q_j-Q_{j-1}\), \(a=Q_1-Q_{-1}=X_0+X_1\). Denote by \(\mathbb E_T\) the position expectation in these rescaled variables, with density proportional to
\[
 \exp\!\left(-Q^{\mathsf T}KQ/2-T\sum_j X_j^4/4\right).
\]
In this section \(\mathbb E_0\) is the centered harmonic Gaussian with covariance \(K^{-1}\). For a linear form \(z\) in \(Q\) and a polynomial \(P_0\), integration by parts gives
\[
 \mathbb E_T[z P_0]
 =(K^{-1}\nabla z)\cdot\mathbb E_T\nabla P_0
 -T\sum_l\mathbb E_0[z X_l]\,\mathbb E_T[P_0 X_l^3].
 \tag{7}
\]
All local moments in these variables are bounded uniformly in \(T,N\). Moreover \(K^{-1}\) has nonnegative entries and row sums \(1/k\), by its convergent geometric series in \((P+P^{-1})/(k+2)\). Hence the absolute sum of coefficients in the last term of (7) is bounded uniformly for \(z=a\) or any \(X_j\).

Define \(\sigma_N^2=\mathbb E_0 X_0^2\), \(b_N=\mathbb E_0a^2\) and \(c_j=\mathbb E_0[aX_j]\). Apply (7) successively with \((z,P_0)=(X_j,X_j),(a,X_j^3),(a,a)\). This yields
\[
 \mathbb E_T X_j^2=\sigma_N^2+O(T),\qquad
 \mathbb E_T[a X_j^3]=3 c_j\sigma_N^2+O(T),\qquad
 \mathbb E_T a^2=b_N-3T\sigma_N^2\sum_j c_j^2+O(T^2).
\]
The errors are uniform in \(j,N\). Since \(c_0+c_1=b_N\), the static numerator divided by \(T\) is
\[
 \mathbb E_T[(a+T(X_0^3+X_1^3))^2]
 =b_N+3T\sigma_N^2\left(2b_N-\sum_j c_j^2\right)+O(T^2).
 \tag{8}
\]
No differentiation of the interacting Gibbs measure in a growing volume is needed.

The infinite-line inverse stiffness has entries \(\rho^{|i-j|}/\sqrt{k(k+4)}\); its periodization gives the finite inverse. Thus \(b_N\to b=2\rho\) and \(\sigma_N^2\to \sigma^2=2\rho/(1+\rho)\). For \(a=v^{\mathsf T}Q\),
\[
 \sum_j c_j^2=v^{\mathsf T}K^{-1}(K-kI)K^{-1}v
 = b_N+k\,\partial_k b_N
 \longrightarrow 2(\rho+k\rho').
\]
Termwise differentiation of the periodization is valid locally uniformly for \(k>0\) by exponential decay, and \(\rho'=-\rho/\sqrt{k(k+4)}\). On substituting into (8) and dividing by \(8\gamma\) in (6), the constant is \(\rho/(4\gamma)\), and the linear coefficient is
\[
 \frac{3\sigma^2}{4\gamma}(\rho-k\rho')
 =\frac{3\rho^2}{\gamma(1+\rho)^2}.
\]
This proves (1). For \(k=1/2\) one has \(\rho=1/2\) and \(D(T)=1/(8\gamma)+T/(3\gamma)+O_\gamma(T^2)\).

The accompanying script verify_low_t_bulk.py checks the inverse-stiffness identity in odd and even volumes, the harmonic conservation law, the static covariance identities, the limiting coefficients, and the current identities in Section 5 with exact rational or symbolic arithmetic.

## 5. The dynamical correction has exact order \(T^2\)

The symmetric-current bound in (6) has a strict gap at order \(T^2\). To see this, define \(G_1=AJ_s\). Writing \(F_i^{\rm b}=V'(r_i)\) for the bond force, differentiation gives
\[
 G_1=\tfrac12\sum_i\left[(U_i+U_{i+1})F_{i+1}^{\rm b}
           -(p_{i+1}^2-p_i^2)V''(r_{i+1})\right].
\]
The bond contribution to \(U_i+U_{i+1}\) is \(F_i^{\rm b}-F_{i+2}^{\rm b}\), so the two sums of adjacent force products cancel by an index shift. The remaining harmonic terms are
\[
 \tfrac{k}{2}\sum_i(q_{i+1}^2-q_i^2)-\tfrac12\sum_i(p_{i+1}^2-p_i^2)=0.
\]
Thus
\[
 G_1=\frac{k}{2}\sum_i(q_i+q_{i+1})r_{i+1}^3
      -\frac32\sum_i p_i^2(r_i^2-r_{i+1}^2).
 \tag{9}
\]
All momentum powers in (9) are even, hence \(BG_1=0\). Centering follows from Gibbs antisymmetry, \(\mathbb E G_1=\langle 1,AJ_s\rangle=-\langle A1,J_s\rangle=0\). Each \(A_i\) toggles just the \(i\)th sign parity, so \(LG_1=AG_1\) is a sum of single-sign odd terms of degrees four and six. The joint position and momentum Gibbs law is \(\min(k,1)/T\)-strongly log-concave. Its Poincaré inequality applied to the local cubic derivatives of (9) gives \(\|G_1\|^2\le C_k NT^4\). By parity, finite overlap and the minimum degree four of the terms in \(AG_1\), we also have \(\|AG_1\|^2\le C_k' NT^4\).

The conditional variance over the momenta gives the lower bound
\[
 \|G_1\|^2\ge\frac92 NT^4\,\mathbb E_T[(X_0^2-X_1^2)^2].
\]
The last expectation differs by \(O_k(T)\) from its harmonic value \(4[(\sigma_N^2)^2-(\mathbb E_0 X_0X_1)^2]\). This follows from (7) applied recursively to monomials of degrees four and two, with the uniform moment and absolute row-sum bounds. The harmonic value has a strictly positive limit since \(X_0,X_1\) are nonproportional Gaussian linear forms in a nondegenerate covariance. Hence there are \(c_k>0,T_0>0\) such that for sufficiently large \(N\) and \(0<T<T_0\), \(\|G_1\|^2\ge c_kNT^4\).

The current \(J_s+s LG_1\) has the same bulk conductivity as \(J_s\) for every fixed real \(s\), by the argument of Section 1. It is still an eigenfunction of \(B\) with eigenvalue \(2\gamma\). Since \(\langle J_s,AG_1\rangle=-\|G_1\|^2\), its static upper bound has numerator
\[
 \|J_s+sAG_1\|^2
 =\|J_s\|^2-2s\|G_1\|^2+s^2\|AG_1\|^2.
\]
Choosing \(s=c_k/C_k'\) improves the squared-current bound by at least \(c_k^2NT^4/C_k'\). The uniformity in volume allows the same order of limits as in Section 3. Combining this with (6) yields
\[
 c_{k,\gamma} T^2
 \le \frac{\mathbb E_{\mathbb Z,T}[(V'(r_0)+V'(r_1))^2]}{8\gamma T}-D(T)
 \le C_{k,\gamma}T^2,\qquad 0<T<T_0.
\]
This locates the first departure from the static symmetric-current approximation. It does not specify the second Taylor coefficient of \(D\).
