# Dynamical distillation of a corner skin branch with a unique slowest mode

Physics Commons PC-2620: <https://openrsi.foundation/openrsi-physics/#commons/p/PC-2620>.

## 1. Result

We give a single loss-only, two-orbital lattice model with fixed finite-range Hamiltonian and jump coefficients, defined on every square sample of linear cell size $N\ge2$. Its one-particle drift has a complete eigenbasis and is similar, by a positive diagonal gauge, to a complex symmetric matrix. There are exactly $N$ corner-localized boundary population modes, a bulk complement extended in the reciprocal representation, and a unique slowest population mode. The boundary population rates are separated from all bulk population rates by at least $17/40$. The corresponding covariance eigenoperators with at least one bulk index are separated from the entire boundary covariance branch by at least $9/80$.

For a single excitation initially at the corner $s=(0,0,A)$, the unconditioned corner occupation satisfies

$$\lim_{t\to\infty}e^{\Gamma_*t}n_s(t)=\left[\frac{2\sin^2(\pi/(N+1))}{(N+1)Z_N}\right]^2>0,\qquad Z_N=\sum_{l=0}^{N-1}4^{-l},\tag{1}$$

where $\Gamma_*=9/8-(1/10)\cos(\pi/(N+1))$. In particular, the target is visible in the unconditioned full Lindblad evolution, including recycling into the vacuum.

The registered existence theorem is formalized in `submission/Solution.lean`. The correspondence between the analytic construction and the formal statement is described in `FORMALIZATION.md`; the verification record is given in `CHECKER_STATUS.md`. The independent program `verify_registered_model.py` reproduces finite-size tests of the explicit model. A complementary model with a uniform-in-size density estimate for a fully occupied initial state is presented in `uniform_filling_construction.md`.

## 2. Fixed local couplings and open termination

Let $A$ sites occupy every cell $(x,y)\in\{0,\ldots,N-1\}^2$. Let $B$ sites occupy $0\le x<N$, $0\le y<N-1$. The sample therefore has $N(2N-1)$ sites. The last $B$ layer in the vertical direction is omitted for every $N$. Both directions are open, and all coefficients below are independent of $N$.

We set $\hbar=1$ and write $f_p$ for the fermionic annihilation operator at site $p$. The loss-only Lindblad equation is

$$\dot\rho=-i[H,\rho]+\sum_k\left(J_k\rho J_k^\dagger-\frac12\{J_k^\dagger J_k,\rho\}\right).$$

Use the convention $H=\sum_{p,q}h_{pq}f_p^\dagger f_q$. Within each horizontal row of either orbital, put

$$h_{(x,y,a),(x+1,y,a)}=\frac{3i}{160},\qquad h_{(x+1,y,a),(x,y,a)}=-\frac{3i}{160}.$$

In each vertical column, use the real hopping $h_{A_y,B_y}=h_{B_y,A_y}=1$ and $h_{A_{y+1},B_y}=h_{B_y,A_{y+1}}=2$; other entries vanish. Thus the parent is Hermitian. We use four loss channels, two for each orbital, with the following fixed templates at every integer anchor $(b_x,b_y)$ in the square $\{-1,\ldots,N\}^2$:

$$J^{\rm site}_{a,b}=d_a f_{b_x,b_y,a},\qquad J^{\rm bond}_{a,b}=\frac14(f_{b_x,b_y,a}-f_{b_x+1,b_y,a}),\quad d_A=1,\ d_B=\frac32.$$

Any operator referring to an absent site is zero. In particular, the bond templates at the two horizontal endpoints retain their one-site terms. These are exactly translated finite-range templates of radius one. Each occupied site belongs to two bond templates, counting the truncated ones. No boundary-dependent coefficients are required.

For $J_k=\sum_p\ell_{kp}f_p$, define $G_{pq}=\sum_k\overline{\ell_{kp}}\ell_{kq}$ and $K=-ih-G/2$. The diagonal entries of $G$ are $d_a^2+1/8$, and the horizontal off-diagonal entries are $-1/16$. All other off-diagonal entries of $G$ vanish. In particular $G\succeq I$ because the site losses alone give that bound. The two horizontal drift entries, ordered from $(x,y,a)$ to $(x+1,y,a)$ as row and column, are

$$K_{x,x+1}=\frac{3}{160}+\frac1{32}=\frac1{20},\qquad K_{x+1,x}=-\frac{3}{160}+\frac1{32}=\frac1{80}.$$

The vertical entries are $-i$ and $-2i$ on the two SSH bonds, in both directions. The drift graph is strongly connected: vertical paths connect all sites within a column, and horizontal paths connect the columns. For $N\ge2$, a horizontal asymmetric bond and a vertical bond between distinct cells both exist.

Order sites by horizontal coordinate and then by vertical orbital. Let $P_N$ be the adjacency matrix of the uniform open path of length $N$, and let $T$ be the $N\times(N-1)$ matrix with $T_{l,l}=1$, $T_{l+1,l}=2$, for $0\le l<N-1$. Set $D_x=\operatorname{diag}(2^{-x})_{x=0}^{N-1}$ and

$$K_x=\frac1{40}D_x P_N D_x^{-1},\qquad K_y=\begin{pmatrix}-\frac9{16}I_N&-iT\\-iT^\mathsf{T}&-\frac{19}{16}I_{N-1}\end{pmatrix}.$$

The full drift is the Kronecker sum $K=K_x\otimes I+I\otimes K_y$. Thus $(D_x\otimes I)^{-1}K(D_x\otimes I)=P_N/40\otimes I+I\otimes K_y$ is complex symmetric, with gauge constants $r_x=1/2$, $r_y=1$. The unequal horizontal amplitudes implement a non-Hermitian skin effect: if the horizontal coordinate is closed periodically, the horizontal dispersion is $(1/20)e^{ik}+(1/80)e^{-ik}$, an ellipse winding once about zero. The open path has real reciprocal eigenvalues and right eigenvectors weighted by $2^{-x}$.

## 3. Complete eigenbasis and reciprocal localization

For $k=1,\ldots,N$ put $\theta_k=k\pi/(N+1)$ and

$$X_k(x)=\sqrt{\frac2{N+1}}\sin[(x+1)\theta_k],\qquad \mu_k=\frac1{20}\cos\theta_k.$$

The columns $X_k$ form a real orthonormal eigenbasis of $P_N/40$. This follows by the sine addition formula with zero values at the two fictitious endpoints, distinct cosine eigenvalues and $\sum_{x=0}^{N-1}\sin^2[(x+1)\theta_k]=(N+1)/2$. The horizontal right eigenvectors are $D_x X_k$ and their inverse rows are $X_k^\mathsf{T}D_x^{-1}$.

Let $v_0$ have entries $(-1/2)^y/\sqrt{Z_N}$ on $A$ and zero on $B$. It is in $\ker T^\mathsf{T}$, has unit norm, and is the right and Hermitian left eigenvector of $K_y$ with eigenvalue $-9/16$. The matrix $T^\mathsf{T}T$ has diagonal 5 and off-diagonal 2. For $l=1,\ldots,N-1$, put

$$b_l(y)=\sqrt{\frac2N}\sin[(y+1)l\pi/N],\quad s_l^2=5+4\cos(l\pi/N),\quad a_l=Tb_l/s_l.$$

Then $s_l>1$, the $b_l$ form an orthonormal basis on $B$, and the $a_l$ form an orthonormal basis of the complement of $v_0$ on $A$. Each pair spans an invariant two-dimensional space of $K_y$ with matrix

$$-\frac78 I_2+\begin{pmatrix}5/16&-is_l\\-is_l&-5/16\end{pmatrix}.$$

The eigenvalues are $-7/8\pm i\omega_l$ with $\omega_l=\sqrt{s_l^2-(5/16)^2}>0$. The normalized columns in this basis are $(1,z_{l,\pm})^\mathsf{T}/\sqrt2$, where $z_{l,\pm}=(5/16\mp i\omega_l)/(is_l)$ has modulus one. Their difference is nonzero; hence each two-column block $Q_l=2^{-1/2}\left(\begin{smallmatrix}1&1\\z_{l,+}&z_{l,-}\end{smallmatrix}\right)$ has the explicit inverse

$$Q_l^{-1}=\frac{\sqrt2}{z_{l,-}-z_{l,+}}\begin{pmatrix}z_{l,-}&-1\\-z_{l,+}&1\end{pmatrix}.$$

Write $U_y$ for the real orthogonal matrix with columns $v_0,(a_l,0),(0,b_l)$ in this order and $Q=1\oplus_l Q_l$. The vertical eigenvector matrix is $Y=U_yQ$ with inverse $Q^{-1}U_y^\mathsf{T}$. The full eigenvector matrix is $V=(D_x X)\otimes Y$ with two-sided inverse $W=(X^\mathsf{T}D_x^{-1})\otimes(Q^{-1}U_y^\mathsf{T})$, where $X$ has columns $X_k$. Multiplication of the displayed factors verifies both inverse identities. The eigenvalues of $K$ are

$$\lambda_{k,0}=\mu_k-9/16,\qquad \lambda_{k,l,\pm}=\mu_k-7/8\pm i\omega_l.\tag{2}$$

These formulas define a complete basis, even if some eigenvalues of distinct blocks coincide. Mode labels can be identified with the site set by identifying the vertical label 0 with $A_0$, and the two labels $(l,+),(l,-)$ with $A_l,B_{l-1}$, respectively; the horizontal label $k$ corresponds to $x=k-1$. The boundary branch has precisely the $N$ labels $(k,0)$ and its complement has $2N(N-1)>0$ labels.

### Uniform marginal and tail estimates

Choose $C=32$ and $q=1/2$. Let $v$ be any right eigenvector and $w=(D_x^{-1}\otimes I)v$ its reciprocal vector. Every reciprocal horizontal marginal of its normalized squared mass is at most $2/(N+1)\le C/N$. For a boundary column, the normalized reciprocal vertical mass at $y$ is $4^{-y}/Z_N$, so its tail beyond $y\ge h$ is at most $(4/3)4^{-h}\le Cq^h$.

For a bulk column, the vertical $B$ amplitude is bounded by $\sqrt{2/N}/\sqrt2=1/\sqrt N$; the $A$ amplitude is bounded by $3\sqrt{2/N}/(\sqrt2 s_l)\le3/\sqrt N$. This uses $a_l=Tb_l/s_l$ and at most two terms of total absolute coefficient three per row. The normalized squared mass summed over both orbitals at a fixed cell coordinate $y$ is therefore at most $10/N\le C/N$.

For a boundary column in the physical representation, use $|\sin((x+1)\theta)|\le (x+1)|\sin\theta|$ (induction using the sine addition formula). Its horizontal normalized mass at $x$ is bounded by $(x+1)^2 4^{-x}$: the denominator is at least the squared amplitude at $x=0$. The vertical normalized mass is at most $4^{-y}$. Thus, for every integer $h\ge0$,

$$\begin{aligned}
\sum_{x+y\ge h}\frac{|v(x,y,A)|^2}{\|v\|^2}&\le 2^{-h}\sum_{x,y\ge0}(x+1)^2 2^{-(x+y)}\\
&=24\,2^{-h}\le Cq^h.
\end{aligned}$$

The sum follows from $\sum_{x\ge0}(x+1)^2 z^x=(1+z)/(1-z)^3$ at $z=1/2$. All inequalities are valid uniformly in $N$ and in the mode label. They establish reciprocal edge localization and extension, physical corner localization, and reciprocal extension of the bulk states in both directions.

## 4. Strict target and uniform separation of decay rates

For indices $j,k$ the covariance decay rate is $\Gamma_{jk}=-\operatorname{Re}\lambda_j-\operatorname{Re}\lambda_k$. Since $|\mu_k|<1/20$, the population rate of any boundary mode lies strictly between $9/8-1/10$ and $9/8+1/10$; that of any bulk mode lies strictly between $7/4-1/10$ and $7/4+1/10$. It follows that every bulk population rate exceeds every boundary population rate by more than $17/40$. We may use the common formal separation constant $\delta=1/5$, since $2\delta=2/5<17/40$. For the covariance spectrum, the smallest rate with one bulk index is $\Gamma_*+5/16$, obtained by using $k=1$ in both horizontal factors. The largest rate with two boundary indices is less than $9/8+1/10$; the smallest rate with a bulk index is greater than $23/16-1/10$. Thus the gap between the entire boundary covariance branch and its complement is greater than $9/80$.

The target is $(k,l)=(1,0)$. The strict monotonicity of cosine on $(0,\pi)$ implies $\mu_1>\mu_k$ for every other $k$, and the bulk separation implies the target is also slower than every bulk mode. Its positive population rate is

$$\Gamma_*=-2\lambda_{1,0}=\frac98-\frac1{10}\cos\frac\pi{N+1}>\frac{41}{40}.$$

The difference between its individual drift decay rate and the next horizontal boundary decay rate is $(\cos\theta_1-\cos\theta_2)/20$, which is positive for every finite sample but decreases as $3\pi^2/[40(N+1)^2]$ at large $N$. The bulk separation is uniform in size; the separation of the unique target within the branch is not.

## 5. Physical trajectory and target visibility

In the invariant vacuum-plus-single-excitation sector, let $s=(0,0,A)$, $u(t)=V\operatorname{diag}(e^{\lambda_j t})We_s$, and let

$$\rho(t)=(1-u(t)^\dagger u(t))|\mathrm{vac}\rangle\langle\mathrm{vac}|+|u(t)\rangle\langle u(t)|.$$

Here the second term acts in the single-excitation subspace. Because $VW=I$ and $KV=V\operatorname{diag}(\lambda_j)$, $u(0)=e_s$ and $\dot u=Ku$. Consequently

$$\frac d{dt}\|u\|^2=u^\dagger(K^\dagger+K)u=-u^\dagger Gu\le-\|u\|^2.$$

Thus $\|u(t)\|^2\le e^{-t}\le1$ for $t\ge0$, so $\rho$ is positive semidefinite and trace one, with initial state $|s\rangle\langle s|$. Its excitation-block derivative is $Kuu^\dagger+uu^\dagger K^\dagger$. The vacuum derivative is $u^\dagger Gu=\sum_k|\sum_p\ell_{kp}u_p|^2$, exactly the recycling term. Both off-diagonal vacuum-excitation blocks are zero throughout. These identities verify every block of the full Lindblad equation, and the vacuum is stationary because all jumps and the Hamiltonian annihilate it.

The target coefficient in $u_s$ is $V_{s,*}W_{*,s}=X_1(0)^2|v_0(A_0)|^2=2\sin^2\theta_1/[(N+1)Z_N]>0$. All other eigenvalues have strictly smaller real part. For fixed $N$, the finite sum yields $e^{-\lambda_{1,0}t}u_s(t)\to V_{s,*}W_{*,s}$. The unconditioned occupation is $n_s(t)=|u_s(t)|^2$, while its vacuum value is zero. Squaring the modulus proves (1). The prefactor is positive at every finite $N$ and scales as $N^{-6}$. The time scale for isolating the target within the boundary branch grows as $N^2$, as follows from the horizontal rate difference in Sec. 4.

## 6. Relation to the complete many-body dynamics

For the number-conserving quadratic Hamiltonian and linear fermionic losses, the same drift acts on the one-particle correlation matrix of arbitrary many-body states: $\dot C=KC+CK^\dagger$. This follows from the canonical anticommutation relations and the adjoint dissipator identity $\mathcal D_J^\dagger(O)=(J^\dagger[O,J]+[J^\dagger,O]J)/2$ for quadratic $O$. Hence the matrices $v_jv_k^\dagger$ are a complete basis of covariance eigenoperators with eigenvalues $\lambda_j+\overline{\lambda_k}$. The mean total particle number obeys $\frac d{dt}\operatorname{tr}C\le-\operatorname{tr}C$, so the vacuum is the unique stationary state even on the complete finite Fock space.

For completeness, the no-recycling part of the many-body generator acts on ket and bra by the second quantization of $K$ and its adjoint. On the $p$-particle sector this operator is the additive exterior-power lift of $K$, with eigenvalues $\sum_{j\in J}\lambda_j$, $|J|=p$. Recycling lowers ket and bra occupation simultaneously by one, so the generator is block triangular in the sum of their particle numbers. Its complete spectrum, with multiplicities, is $\{\sum_{j\in J}\lambda_j+\sum_{k\in L}\overline{\lambda_k}:J,L\subseteq\{1,\ldots,N(2N-1)\}\}$. The block-triangular argument determines the spectrum with algebraic multiplicities. In the single-excitation/vacuum sector explicit traceless eigenoperators are $|v_j\rangle\langle v_k|-\langle v_k|v_j\rangle|\mathrm{vac}\rangle\langle\mathrm{vac}|$, as can be checked by the same recycling identity. The population modes of the edge branch therefore correspond to genuine decay eigenoperators of the full Lindblad generator.

## 7. Physical interpretation

The vertical SSH chain has a sublattice-polarized boundary mode because its termination leaves one more $A$ site than $B$ sites. The condition $T^\mathsf{T}v_0=0$ fixes its amplitude ratio to $-1/2$ between consecutive $A$ sites, producing exponential localization at the lower vertical boundary. The loss rate on the $A$ sublattice is smaller than that on the $B$ sublattice. The vertical boundary mode therefore decays more slowly than the vertical bulk modes, whose eigenvectors have equal total squared amplitudes on the two sublattices. The difference between the real parts of their vertical drift eigenvalues is $5/16$. The horizontal dispersion can change the difference between two drift eigenvalues by less than $1/10$, so the vertical decay-rate ordering persists uniformly in the two-dimensional sample.

The Hermitian horizontal hopping and the bond loss contribute to the same drift matrix with different signs for opposite directions. Their combination produces the asymmetric real hopping amplitudes $1/20$ and $1/80$. The corresponding open-boundary right eigenvectors carry the common factor $2^{-x}$. The vertical SSH localization and the horizontal non-Hermitian skin effect consequently concentrate every member of the slow boundary branch near $(0,0,A)$. The monotone horizontal cosine dispersion selects $k=1$ as the unique slowest mode.

Particle loss transfers the missing excitation probability into the vacuum. Since the vacuum has zero local occupation, the unconditional corner density is exactly the squared corner amplitude of the surviving excitation. The positive coefficient in Eq. (1) therefore gives a direct local observable of the asymptotic corner mode. The uniform separation from the bulk branch and the finite-size spacing within the boundary branch describe distinct time scales: the former is bounded away from zero as the sample grows, whereas the latter decreases as $N^{-2}$.

## References

1. F. Yang and E. J. Bergholtz, *Anatomy of higher-order non-Hermitian skin and boundary modes*, Phys. Rev. Research **7**, 023233 (2025). <https://arxiv.org/abs/2405.03750>.
2. F. Yang, M. Zelenayova, P. Molignini and E. J. Bergholtz, *Quantum dynamical signatures of non-Hermitian boundary modes*, arXiv:2506.16308. <https://arxiv.org/abs/2506.16308>.
3. Physics Commons, PC-2620, <https://openrsi.foundation/openrsi-physics/#commons/p/PC-2620>.
