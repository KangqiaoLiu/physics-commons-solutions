# Corner-localized slow decay modes in a two-dimensional Lindblad lattice

## 1. Result

We construct a connected square lattice of odd linear size $N=2m+1$, for every integer $m\geq1$, with open boundaries in both spatial directions. The Hamiltonian is Hermitian, and the Lindblad jump operators describe particle loss on sites and nearest-neighbor bonds. The one-particle correlation matrix has a basis of decay eigenoperators. Among them, $N$ population eigenoperators are associated with a branch of single-particle modes localized at the same corner. Their decay rate is $2$, whereas every population eigenoperator associated with a bulk-band mode has decay rate $13/5$. The gap between the slow correlation-matrix eigenspace and every eigenoperator containing a bulk-band index is $3/10$.

For an initially fully occupied fermionic lattice, let $n_c(t)$ be the unconditioned occupation of the selected corner and let $n_c^{\mathrm b}(t)$ be the contribution of the boundary branch to that occupation. We prove

$$
0\leq \frac{n_c(t)-n_c^{\mathrm b}(t)}{n_c^{\mathrm b}(t)}\leq \frac{13}{21}e^{-3t/5},\qquad n_c^{\mathrm b}(t)\geq \frac34e^{-2t}.
\tag{1}
$$

Both estimates hold for every $N$ and every $t\geq0$. The stationary state is the vacuum. We also determine the complete Fock-space Liouvillian spectrum, identify the gap in its number-conserving sector, and construct the traceless many-body eigenoperators corresponding to the corner-localized populations. We also give preparations for which the boundary contribution to the spatial density is a fixed, corner-localized profile multiplied by $e^{-2t}$, including a preparation that selects any individual member of the branch.

## 2. Lattice and local Lindblad operators

We set $\hbar=1$ and use the reciprocal horizontal hopping amplitude as the unit of frequency. The horizontal coordinate is $j=1,\ldots,N$. The vertical sites are ordered as $A_0,B_0,A_1,B_1,\ldots,B_{m-1},A_m$. Let $h_x$ be the real symmetric hopping matrix of an open uniform chain with hopping amplitude $1$. Let $h_y$ be the real symmetric Su–Schrieffer–Heeger (SSH) hopping matrix with amplitude $1$ between $A_l$ and $B_l$ and amplitude $2$ between $B_l$ and $A_{l+1}$. Both hopping matrices have zero diagonal. Introduce

$$
r=\frac45,\qquad S_{jj}=r^{j-1},\qquad h_x^{\mathrm{nr}}=Sh_xS^{-1},\qquad w=r^{-1}-r=\frac9{20}.
$$

The two horizontal hopping amplitudes of $h_x^{\mathrm{nr}}$ are $r^{-1}$ from site $j+1$ to site $j$ and $r$ in the reverse direction. The amplitude damping matrices are

$$
K_x=-ih_x^{\mathrm{nr}}-d_x I_N,\qquad K_y=-ih_y-D_y,\qquad K=K_x\otimes I_N+I_N\otimes K_y,
\tag{2}
$$

where $d_x=d_A=1/2$, $d_B=11/10$, and $D_y$ is diagonal with entries $d_A$ and $d_B$ on the respective vertical sublattices. Here $I_N$ is the identity on an $N$-site chain.

Let $a_{j,y}$ denote the fermionic annihilation operator on site $(j,y)$, and write $u,v$ for combined site indices. The Hermitian many-body Hamiltonian and the loss operators are

$$
H=\sum_{u,v}h_{uv}a_u^\dagger a_v,\qquad h=\frac{41}{40}h_x\otimes I_N+I_N\otimes h_y,
\tag{3}
$$

$$
L_{j,y}^{\mathrm{bond}}=\sqrt{w}(a_{j,y}+ia_{j+1,y}),\quad j=1,\ldots,N-1,
\qquad
L_{j,y}^{\mathrm{site}}=\sqrt{2d_x+2d_y-w n_j}\,a_{j,y}.
\tag{4}
$$

Here $d_y$ is the damping parameter on site $y$, and $n_j$ is the number of horizontal bonds incident on site $j$, equal to one at an endpoint and two otherwise. The squared coefficient of each site loss is at least $11/10$. The coherent hopping connects the entire two-dimensional lattice, and all jumps are supported on at most two adjacent sites.

For $L_\mu=\sum_u l_{\mu u}a_u$, define the positive semidefinite matrix $G_{uv}=\sum_\mu l_{\mu u}^*l_{\mu v}$. Equations (3)–(4) give

$$
G=\big[2d_x I_N+i(h_x^{\mathrm{nr}}-(h_x^{\mathrm{nr}})^\dagger)\big]\otimes I_N+2I_N\otimes D_y,
\qquad -ih-G/2=K.
\tag{5}
$$

The diagonal entries of the bond contribution are canceled by the $-wn_j$ term of the site loss, leaving the prescribed diagonal damping. Its upper off-diagonal entry is $iw$, and its lower off-diagonal entry is $-iw$. Thus (5) gives the two nonreciprocal hopping amplitudes in (2) with the stated signs. The site losses alone imply $G\succeq (11/10)I_{N^2}$.

The density operator obeys the full Lindblad equation

$$
\dot\rho=-i[H,\rho]+\sum_\mu\left(L_\mu\rho L_\mu^\dagger-\frac12\{L_\mu^\dagger L_\mu,\rho\}\right).
\tag{6}
$$

Define the one-particle correlation matrix by $C_{uv}=\operatorname{tr}(\rho a_v^\dagger a_u)$. The canonical anticommutation relations imply $[a_v^\dagger a_u,a_z]=-\delta_{vz}a_u$ and $[a_z^\dagger,a_v^\dagger a_u]=-\delta_{uz}a_v^\dagger$. Using

$$
\mathcal D_L^\dagger(O)=\tfrac12\big(L^\dagger[O,L]+[L^\dagger,O]L\big)
$$

for each jump and the commutator with (3), we obtain the exact equation

$$
\dot C=KC+CK^\dagger,\qquad C(t)=e^{Kt}C(0)e^{K^\dagger t}.
\tag{7}
$$

This equation includes the effect of all loss events in (6). Since $C\succeq0$, the total mean particle number satisfies

$$
\frac{d}{dt}\operatorname{tr}C=-\operatorname{tr}(GC)\leq-\frac{11}{10}\operatorname{tr}C.
$$

The vacuum is stationary and the probability of a nonvacuum state is bounded by the mean particle number. The trace distance to the vacuum is bounded above by twice the square root of the nonvacuum probability, and therefore tends to zero. The vacuum is the unique stationary state.

## 3. The boundary branch and its localization

The horizontal right eigenvectors and eigenvalues are

$$
u_k(j)=r^{j-1}\sin(q_k j),\qquad q_k=\frac{k\pi}{N+1},\qquad \lambda^x_k=-d_x-2i\cos q_k,\qquad k=1,\ldots,N.
\tag{8}
$$

The nonunitary similarity transformation in (2) gives a complete eigenbasis. If the horizontal boundary is made periodic by adding the same two directed hopping amplitudes on the closing bond, the corresponding hopping dispersion is $r^{-1}e^{iq}+re^{-iq}$. Its complex spectrum is an ellipse with nonzero winding about the origin. Under open horizontal boundaries the eigenvalues of $h_x^{\mathrm{nr}}$ are real, and the eigenvectors acquire the factor $r^{j-1}$. This is the non-Hermitian skin effect along the horizontal direction.

The vertical SSH hopping matrix can be written in the sublattice basis as

$$
h_y=\begin{pmatrix}0&T\\T^\dagger&0\end{pmatrix},
$$

where $T$ is an $(m+1)\times m$ matrix with column $l$ having entries $1$ on $A_l$ and $2$ on $A_{l+1}$. Its kernel on the $A$ sublattice is one-dimensional: $T^\dagger v_0=0$ with

$$
(v_0)_{A_l}=(-1/2)^l,\qquad (v_0)_{B_l}=0,\qquad Z=\|v_0\|^2=\sum_{l=0}^m4^{-l}.
\tag{9}
$$

The vector $v_0$ is understood as a vector on the full vertical chain when used below. This is the SSH boundary mode at the weak-bond termination. The underlying periodic SSH hopping has off-diagonal Bloch element $1+2e^{iq}$, whose winding about zero is nonzero. The sublattice-dependent damping leaves the boundary eigenvector unchanged, with $K_yv_0=-d_Av_0$ and $K_y^\dagger v_0=-d_Av_0$.

The eigenvalues of $T^\dagger T$ are $s_l^2=5+4\cos[l\pi/(m+1)]$ for $l=1,\ldots,m$. The corresponding singular vectors reduce $K_y$ to the boundary eigenvalue and $m$ two-dimensional blocks

$$
K_{y,l}=-a I_2+B_l,\qquad a=\frac45,\qquad B_l=b\sigma_z-is_l\sigma_x,\qquad b=\frac3{10},
\tag{10}
$$

where $\sigma_x,\sigma_y,\sigma_z$ are the Pauli matrices in the two-dimensional singular-vector basis. The bulk-band eigenvalues are $-a\pm i\sqrt{s_l^2-b^2}$. Since $s_l\geq1>b$, all these blocks are diagonalizable.

The eigenvectors of $K$ are products of the horizontal and vertical eigenvectors. In particular, the $N$ vectors $u_k\otimes v_0$ form the boundary branch, with eigenvalues $-1-2i\cos q_k$. Every remaining eigenvector has real eigenvalue part $-13/10$. There are $N(N-1)$ such bulk-band eigenvectors.

The boundary branch is localized in both directions. From $|\sin(jq)|\leq j|\sin q|$ and $\sin q_k\ne0$,

$$
\frac{|u_k(j)|^2}{\|u_k\|^2}\leq j^2r^{2(j-1)},\qquad
\frac{|u_k(1)|^2}{\|u_k\|^2}\geq \frac{(1-r^2)^3}{1+r^2}.
\tag{11}
$$

The tail of the first bound is summable independently of $k$ and $N$. The vertical probability on $A_l$ is $4^{-l}/Z$, and that on $B_l$ is zero. Therefore each normalized boundary eigenvector has corner weight at least

$$
c_* =\frac34\frac{(1-r^2)^3}{1+r^2}>0.
\tag{12}
$$

For the vertical bulk-band eigenvectors, the two coefficients in each singular-vector block have equal absolute values: the eigenvalue equation gives a ratio of magnitude $|b\mp i\sqrt{s_l^2-b^2}|/s_l=1$. The normalized right singular vectors on the $B$ sites are standing waves with amplitudes bounded by $\sqrt{2/(m+1)}$. Their partners on the $A$ sites are obtained by applying $T/s_l$, with amplitudes bounded by $3\sqrt{2/(m+1)}$ because $s_l\geq1$. Thus the normalized bulk-band eigenvectors are extended in the vertical direction, and their probability in any fixed vertical strip tends to zero with increasing $N$. They exhibit horizontal skin localization along an edge. The boundary branch contains $N$ corner-localized modes originating from the SSH boundary state. This is a hybrid skin-topological branch of second-order skin modes, coexisting with the first-order skin modes originating from the bulk bands. Its count scales as $N$ for a lattice of $N^2$ sites.

## 4. Decay spectrum in the correlation-matrix sector

Let $R_\alpha$ be the complete set of right eigenvectors of $K$, with eigenvalues $\lambda_\alpha$. The matrices $R_\alpha R_\beta^\dagger$ form a basis of the complex vector space of $N^2\times N^2$ matrices. Indeed, if $R$ is the invertible matrix with columns $R_\alpha$, the map $M\mapsto RMR^\dagger$ is invertible and maps the matrix units to these matrices. The generator in (7) acts on them with eigenvalues $\lambda_\alpha+\lambda_\beta^*$. The decay rate is defined as minus the real part of this eigenvalue.

| Indices $\alpha,\beta$ | Decay rate | Number of basis eigenoperators |
|---|---:|---:|
| Both from the boundary branch | $2$ | $N^2$ |
| One from the boundary branch and one from the bulk bands | $23/10$ | $2N^2(N-1)$ |
| Both from the bulk bands | $13/5$ | $N^2(N-1)^2$ |

The $N$ positive rank-one population eigenoperators $R_kR_k^\dagger$ of the boundary branch are linearly independent. Their decay rate is separated by $3/5$ from the bulk-band population decay rate. Allowing coherences, the slow subspace has dimension $N^2$, and the minimum separation from its complement is $3/10$. These separations are independent of the lattice size.


### 4.1 Full Fock-space Liouvillian and its number-conserving sector

The one-particle correlation spectrum can be embedded in the spectrum of the many-body master equation without assuming a Gaussian initial state. Let $M=N^2$, let $\mathcal H_p=\bigwedge^p\mathbb C^M$ be the $p$-particle Fock sector, and let $\mathrm d\Gamma(K)$ denote the number-conserving second quantization of $K$. The full generator is

$$\mathcal L(\rho)=\mathrm d\Gamma(K)\rho+\rho\,\mathrm d\Gamma(K)^\dagger+\sum_\mu L_\mu\rho L_\mu^\dagger.$$

On $\operatorname{Hom}(\mathcal H_q,\mathcal H_p)$ the first two terms preserve $(p,q)$, while a jump maps this block into $(p-1,q-1)$. Ordering the blocks by $p+q$ makes the generator block triangular. If $\lambda_1,\ldots,\lambda_M$ are the eigenvalues of $K$, its complete spectrum, with algebraic multiplicity, is therefore

$$\operatorname{spec}\mathcal L=\left\{\sum_{\alpha\in A}\lambda_\alpha+\sum_{\beta\in B}\lambda_\beta^*: A,B\subseteq\{1,\ldots,M\}\right\}.$$

Indeed, the wedges of distinct right eigenvectors of $K$ form a basis in each particle-number sector, and the diagonal blocks are diagonalizable with the displayed sums as eigenvalues. This argument establishes the spectrum even if the complete generator has Jordan blocks connecting different particle-number sectors.

The unique zero eigenvalue is the vacuum eigenvalue. On the entire operator space the spectral gap (minimum positive decay rate) is $1$, attained by vacuum--one-particle coherences. On parity-preserving operators the gap is $2$; this is also the gap on number-conserving operators, i.e., those commuting with the total particle number. In the latter invariant subspace the slowest nonstationary spectral subspace has dimension exactly $N^2$, with the next decay rate $23/10$. All blocks with $p=q\ge2$ have decay rate at least $4$. For parity-preserving operators not required to conserve number, the additional $p+q=2$ blocks $(2,0)$ and $(0,2)$ also contain slow eigenoperators, so the dimension $N^2$ is specifically a statement about the number-conserving sector.

The $p=q=1$ modes are explicit eigenoperators of the full trace-preserving generator. Write $|R_\alpha\rangle=\sum_u (R_\alpha)_u a_u^\dagger|\mathrm{vac}\rangle$ for a one-particle right eigenvector. Then

$$\mathcal X_{\alpha\beta}=|R_\alpha\rangle\langle R_\beta|-\langle R_\beta|R_\alpha\rangle|\mathrm{vac}\rangle\langle\mathrm{vac}|$$

satisfies $\mathcal L(\mathcal X_{\alpha\beta})=(\lambda_\alpha+\lambda_\beta^*)\mathcal X_{\alpha\beta}$. The jump term on the one-particle dyad is proportional to the vacuum projector, and trace preservation fixes its coefficient to $-(\lambda_\alpha+\lambda_\beta^*)\langle R_\beta|R_\alpha\rangle$. In particular, for normalized $R_\alpha$ the population eigenoperator is the difference of its one-particle projector and the vacuum projector. This traceless operator has local occupation profile $|(R_\alpha)_u|^2$. For the $N$ boundary modes it is corner-localized and decays at rate $2$, not merely an eigenmode of a non-Hermitian no-jump Hamiltonian. The vacuum subtraction is required by trace preservation; the correlation-matrix population eigenoperators in Section 4 are positive matrices but the corresponding nonstationary density-operator eigenoperators are traceless.

## 5. Unconditioned corner occupation

Define $P=v_0v_0^\dagger/Z$ and $Q=I_N-P$, the orthogonal projectors onto the vertical boundary mode and its complement. Both commute with $K_y$ and $K_y^\dagger$. The following bound on the bulk propagator is uniform in $N$:

$$
\|e^{K_yt}Q\|^2\leq \frac{13}{7}e^{-8t/5}.
\tag{13}
$$

To prove it, introduce the positive definite matrix $M_l=I_2+(b/s_l)\sigma_y$ in the block (10). Direct multiplication gives $B_l^\dagger M_l+M_lB_l=0$, so $(e^{B_lt})^\dagger M_le^{B_lt}=M_l$. The eigenvalues of $M_l$ are $1\pm b/s_l$. Hence $\|e^{B_lt}\|^2\leq (1+b/s_l)/(1-b/s_l)\leq13/7$. The singular-vector decomposition is unitary and the blocks are orthogonal, proving (13).

Consider a physical initial correlation matrix $C(0)=C_x\otimes I_N$, where $0\preceq C_x\preceq I_N$. Such a correlation matrix can be prepared in a fermionic system by independently occupying orthonormal one-particle orbitals with probabilities given by the eigenvalues of $C(0)$. Define $X(t)=e^{K_xt}C_xe^{K_x^\dagger t}$. Because of (2) and (7), the correlation matrix is

$$
C(t)=X(t)\otimes\left[e^{-t}P+e^{K_yt}Qe^{K_y^\dagger t}\right].
\tag{14}
$$

The first term is exactly the contribution of the slow boundary-branch eigenoperators. The second contains only bulk-band indices. The two contributions are positive semidefinite because the initial vertical correlation matrix is the identity and the orthogonal subspaces are invariant.

At the corner $c=(1,A_0)$, let $p=P_{A_0,A_0}=1/Z\geq3/4$. Equation (14) gives

$$
 n_c^{\mathrm b}(t)=p e^{-t}X_{11}(t),\qquad
 0\leq n_c(t)-n_c^{\mathrm b}(t)\leq \frac{13}{7}(1-p)e^{-8t/5}X_{11}(t).
\tag{15}
$$

The bound follows from (13) applied to $Qe_{A_0}$, whose squared norm is $1-p$. Whenever $X_{11}(t)>0$, dividing the two expressions gives the first estimate in (1). In particular, it holds for the following three choices of initial state.

**Uniform filling.** With $C_x=I_N$, the initial state is the fully occupied lattice. Write $U(t)=e^{-ih_xt}$, which is unitary. Equation (8) implies

$$
X_{11}(t)=e^{-t}\sum_{l=1}^N |U_{1l}(t)|^2r^{-2(l-1)}\geq e^{-t}.
$$

This establishes the second estimate in (1). The local occupation becomes dominated by the slow boundary branch at a rate independent of $N$, starting from a state with no spatial localization. The boundary contribution may include oscillations because the slow subspace contains coherences between distinct horizontal modes.

**An initial product of local occupation distributions.** With $C_x=S^2$, the initial local occupations are $r^{2(j-1)}$ on every vertical row. This is realized by independent fermionic occupations on the lattice sites, with the stated probabilities. The identity $e^{K_xt}S^2e^{K_x^\dagger t}=e^{-t}S^2$ yields

$$
 n_c(t)=p e^{-2t}[1+\epsilon_N(t)],\qquad 0\leq\epsilon_N(t)\leq\frac{13}{21}e^{-3t/5}.
\tag{16}
$$

The complete leading spatial density is $e^{-2t}r^{2(j-1)}P_{yy}$. In particular, the limiting fraction of the remaining mean particle number at the corner is

$$
\lim_{t\to\infty}\frac{n_c(t)}{\operatorname{tr}C(t)}=\frac{1-r^2}{1-r^{2N}}p\geq\frac{27}{100}.
\tag{17}
$$

The normalized slow spatial density decays geometrically away from the corner in both directions. At finite $N$, (17) follows by tracing (14) and using (13) on its finite-dimensional bulk subspace. The bound (16) on the local occupation is uniform in $N$; the convergence of the total particle-number fraction is stated for each finite $N$.

**Selection of a single population eigenoperator.** For any $k$, let $C_x=u_ku_k^\dagger/\|u_k\|^2$. The initial state is a Slater determinant with one particle in the normalized orbital $u_k$ on each vertical row. These $N$ orbitals are orthonormal because the rows are distinct. Then $X(t)=e^{-t}C_x$, and the boundary contribution in (14) is exactly the single population eigenoperator $e^{-2t}C_x\otimes P$. Its contribution to the corner occupation has a coefficient of at least $c_*$, by (12). Equation (15) bounds the relative contribution from the bulk bands by $13e^{-3t/5}/21$.

All the occupations above are expectations under the trace-preserving equation (6), with stationary value zero. For example, (16) gives a relative bulk-band contribution below one percent for $t\geq (5/3)\log(1300/21)$, independently of the lattice size. The use of a relative bound at a specified site separates the decay-rate comparison from the transient amplification of the nonnormal horizontal propagator.

## 6. Relation to earlier work

Yang and Bergholtz [1] give exact higher-dimensional non-Hermitian spectra and classify higher-order skin modes by their system-size scaling. They identify the extension of dynamical distillation to the full master equation as a direction for further work in Sec. VI. Yang et al. [2, Secs. II–IV] develop the separation of boundary and bulk decay rates by sublattice dissipation and demonstrate it in a one-dimensional nonreciprocal SSH chain. Their discussion in Sec. VI explicitly extends the motivation to higher-dimensional systems. Sarkar et al. [3] study the coexistence of chiral damping and persistent topological edge modes in a dissipative Hofstadter lattice, and predict dynamical corner localization when both spatial directions are open (Conclusions). The present construction applies the established mechanisms to a two-dimensional array with both directions open. Its contribution is an explicit connected loss-only lattice with an analytically resolved branch of $N$ corner-localized population modes, an exact size-independent decay-rate separation, and the size-independent bounds (1) and (16) on an unconditioned local occupation. The observable estimates use the one-particle correlation matrix of the full Lindblad dynamics, and the exterior-power argument in Section 4.1 determines the complete many-body spectrum.

[1] F. Yang and E. J. Bergholtz, *Anatomy of higher-order non-Hermitian skin and boundary modes*, Phys. Rev. Research **7**, 023233 (2025). https://doi.org/10.1103/PhysRevResearch.7.023233; https://arxiv.org/html/2405.03750v3.

[2] F. Yang, M. Zelenayova, P. Molignini and E. J. Bergholtz, *Quantum dynamical signatures of non-Hermitian boundary modes*, arXiv:2506.16308v2 (2026). https://arxiv.org/abs/2506.16308.

[3] R. Sarkar, S. S. Hegde, A. Narayan and T. Meng, *Chiral damping with persistent edge states from the interplay of topologies in open quantum systems*, Commun. Phys. **9**, 109 (2026). https://doi.org/10.1038/s42005-026-02573-z; https://arxiv.org/abs/2503.07193.
