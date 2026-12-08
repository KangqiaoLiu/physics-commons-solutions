# Exponential clustering does not imply locality of boundary Hamiltonians in injective PEPS

## Abstract

We construct a projected entangled-pair state (PEPS) on square-lattice cylinders using a fixed, site-injective tensor of bond dimension $5$ and physical dimension $1250$. The normalized state satisfies exponential clustering of arbitrary supported physical operators, with constants independent of the circumference. Nevertheless, the logarithm of the right-half Gram matrix and the virtual entanglement Hamiltonian admit no Hermitian interaction decomposition with uniformly vanishing operator-norm tails. The obstruction arises from phase coexistence in the low-temperature Ising model encoded in the norm of the PEPS. A boundary magnetic field selects the positive-magnetization phase on the full cylinder, while a particular virtual cut configuration leaves the right half at zero field. Changing two well-separated cut labels then produces a finite mixed difference of the logarithm of its partition function. This yields an explicit counterexample to the implication in Physics Commons PC-7037.

## 1. Geometry and statement of the result

For each integer $L\geq3$, consider the square-lattice cylinder

$$\Lambda_L=\{0,\ldots,2L-1\}\times\mathbb Z/L\mathbb Z.$$

Nearest-neighbor edges join sites in the axial and circumferential directions, with periodic boundary conditions in the latter. The distance between sites is the axial distance plus the shorter arc distance in the circumferential direction. The cut between axial coordinates $L-1$ and $L$ divides the cylinder into halves $A$ and $B$, each containing $L^2$ sites. At every site use the same tensor $T:(\mathbb C^D)^{\otimes4}\to\mathbb C^d$. Contract internal virtual bonds with the unnormalized maximally entangled vector $\sum_{j=0}^{D-1}|j,j\rangle$ and fix both exterior ends to the virtual basis vector $|0\rangle$ on every open leg. Write $|\psi_L\rangle$ for the resulting nonzero vector, and use normalized expectations throughout.

Let $V_A,V_B$ denote the maps from the common virtual cut space $(\mathbb C^D)^{\otimes L}$ into the physical Hilbert spaces of the two halves. Define

$$G_S=V_S^\dagger V_S\quad(S=A,B),\qquad R=G_A^{1/2}G_B^{\mathsf T}G_A^{1/2},\qquad \rho_\partial=R/\operatorname{Tr}R.$$

The transpose is taken in the common virtual basis. Indeed, the coefficient matrix of $|\psi_L\rangle$ is $V_AV_B^{\mathsf T}$; the polar decomposition of $V_A$ identifies the nonzero spectrum of the normalized physical reduced density operator with that of $\rho_\partial$. Define the virtual entanglement Hamiltonian by $H_\partial=-\log\rho_\partial$.

For a positive definite matrix family $M_L$ on the cut, the uniform locality condition of PC-7037 requires decompositions

$$\log M_L=c_L I+\sum_{X\subseteq\mathbb Z/L\mathbb Z}\Phi_L(X),\qquad
\sum_{X\ni i:\,\operatorname{diam}(X)\geq r}\|\Phi_L(X)\|_{\rm op}\leq f(r),\tag{1}$$

where $c_L$ is real, each $\Phi_L(X)$ is Hermitian and acts as the identity outside $X$, the diameter is measured in the shorter arc distance, and a single function $f$ tends to zero as the integer $r\to\infty$. The same condition applies to $-\log M_L$ upon reversing the signs of the interactions. An operator supported on a physical set $X$ is understood in the same tensor-product sense.

**Theorem.** There exists a fixed site-injective tensor with $D=5$ and $d=1250$ such that, for all $L\geq3$, all nonempty physical supports $X,Y$, and all operators $P,Q$ supported on $X,Y$, respectively,

$$|\langle PQ\rangle-\langle P\rangle\langle Q\rangle|\leq C|X||Y|\,\|P\|_{\rm op}\|Q\|_{\rm op}e^{-\mu r},\qquad r=\operatorname{dist}(X,Y),\tag{2}$$

with positive constants $C,\mu$ independent of $L$. All three matrices $G_A,G_B,\rho_\partial$ are positive definite. For either $M_L=G_B$ or $M_L=\rho_\partial$, every family of decompositions of the form (1) has a per-bond interaction-tail bound satisfying

$$f(r)>\tfrac14\log(1.99)\qquad(r=1,2,\ldots).\tag{3}$$

Consequently, neither family satisfies (1) with $f(r)\to0$.

The proof uses elementary finite-volume estimates at a fixed sufficiently low temperature. All logarithms are natural.

## 2. The local tensor and its Ising representation

Set $K=10^{12}$. The five virtual labels are $0,1,2,3,4$. Use an orthonormal physical basis $|s,l,r,d_0,u\rangle$ with $s\in\{-1,+1\}$ and $l,r,d_0,u\in\{0,1,2,3,4\}$; these four labels correspond to the left, right, down and up legs, respectively. Define the following positive functions of $s$.

| Virtual label $j$ | $a_j(s)$ (right leg) | $b_j(s)$ (left leg) | $c_j(s)$ (vertical leg) |
|---|---|---|---|
| 0 | $1$ | $K^s$ | $1$ |
| 1 | $1$ | $K^{-s}$ | $1$ |
| 2 | $1$ | $1$ | $1$ |
| 3 | $K^s$ | $K^s$ | $K^s$ |
| 4 | $K^{-s}$ | $K^{-s}$ | $K^{-s}$ |

The local map is

$$T|l,r,d_0,u\rangle=\sum_{s=\pm1}\sqrt{b_l(s)a_r(s)c_{d_0}(s)c_u(s)}\,|s,l,r,d_0,u\rangle.\tag{4}$$

The images of distinct virtual basis vectors are orthogonal and have strictly positive norms, so $T$ is injective. Its dimensions and entries are fixed for the entire sequence of cylinders. The map from the cut space to either half is a composition of two injective maps: adjoining the fixed end vectors and nonzero internal maximally entangled vectors, followed by the tensor product of the local maps (4). Hence $V_A,V_B$ are injective and their Gram matrices are positive definite. Joining the cut by another nonzero maximally entangled vector also gives a nonzero global vector.

The squared amplitudes of this vector define a probability law on the spins and virtual edge labels recorded in the physical basis. Each internal edge has one shared label. Summing over the label of a horizontal or vertical edge with endpoint spins $s,t$ gives, respectively,

$$\begin{aligned}
W_x(s,t)&=\sum_{j=0}^4a_j(s)b_j(t)=K+K^{-1}+1+K^{s+t}+K^{-s-t},\\
W_y(s,t)&=\sum_{j=0}^4c_j(s)c_j(t)=3+K^{s+t}+K^{-s-t}.
\end{aligned}\tag{5}$$

For each direction $e=x,y$, write $W_e(s,t)=A_e e^{J_e st}$ with $A_e>0$. The ferromagnetic Ising couplings obey

$$e^{-2J_x}=\frac{K+K^{-1}+3}{K+K^{-1}+1+K^2+K^{-2}}<\frac{2}{K},\qquad e^{-2J_y}=\frac{5}{3+K^2+K^{-2}}<\frac{2}{K}.\tag{6}$$

At the left exterior end, label $0$ contributes $b_0(s)=e^{hs}$ with $h=\log K$. At the right exterior end it contributes $a_0(s)=1$. The marginal spin distribution on the full cylinder is thus the anisotropic ferromagnetic Ising model with couplings $J_x,J_y$, a field $h$ at each site of the left end, and a free right end. Conditional on the spins, the internal edge labels are independent, with probabilities proportional to the corresponding factors in (5).

## 3. Two finite-volume percolation estimates

We first establish the estimates needed for the Ising correlations. Let $\Lambda_{L,m}=\{0,\ldots,m-1\}\times\mathbb Z/L\mathbb Z$ with $m=L$ or $2L$. For a wired left end, add a vertex $w$ adjacent to all sites of the leftmost column. For two free ends, use the ordinary cylinder graph. In both cases, distances refer to the ordinary lattice sites. Consider independent bond percolation in which each edge is closed with probability at most $q$, with $0<q\leq8/K$. Let $A_0=10^6$.

**Lemma 1.** In the free-end graph, for any two ordinary sites $u,v$,

$$\Pr(u\not\leftrightarrow v)\leq A_0\sum_{k\geq1}(k+1)^4(4q)^k.\tag{7}$$

In the wired graph, let $C_w$ be the open cluster of $w$. If $u,v$ have distance $r$, then

$$\Pr(u,v\text{ belong to the same nearest-neighbor component of }\Lambda_{L,m}\setminus C_w)\leq A_0\sum_{k\geq\max(1,\lceil r/16\rceil)}(k+1)^4(4q)^k.\tag{8}$$

Here the components of the complement use all ordinary nearest-neighbor edges whose endpoints lie in the complement, independently of their open or closed status.

**Proof.** In (7), take the open cluster containing $u$ and the connected component $U$ of its ordinary graph complement containing $v$. In (8), take the component $U$ of the ordinary graph complement of $C_w$ containing both $u$ and $v$. In either case, $U$ is connected and its complement in the respective graph is connected: every other component of the complement of the original open cluster has an edge to that cluster. All edges in the cut $\delta U$ are closed. Therefore $\delta U$ is a bond, meaning a minimal nonempty edge cut. The cylinder graph has a planar embedding as an annulus, with the wired vertex, when present, drawn in the inner disk. By planar graph duality a bond corresponds to a simple cycle in the dual graph. To see this, the dual edges of any cut form an even subgraph and hence decompose into cycles; a proper dual cycle would give a smaller nonempty cut, contrary to minimality. The dual has degree at most four at ordinary faces (rectangles and, at the wired end, triangles). Each free end gives one exceptional face of degree $L$.

Write $k=|\delta U|$. We first control the geometry when $k<L/2$. An axial row consists of all sites with a fixed circumferential coordinate. Call a row uncut if none of its axial edges, including its edge to $w$ when present, belongs to $\delta U$. At least $L-k$ rows are uncut. In the wired case every uncut row lies on the side containing $w$. In the free case, if two uncut rows lay on opposite sides, every one of the $m$ circumferential columns would contain a cut edge, contradicting $k<L/2\leq m$. Thus all uncut rows lie on one side. The other side, denoted by $U_0$, contains no wired vertex and meets at most $k$ rows. Every column meeting $U_0$ also meets an uncut row outside $U_0$, so it contains at least two circumferential cut edges. Hence $U_0$ meets at most $k/2$ columns. Since $U_0$ is connected, its projections onto the axial interval and circumferential cycle are connected. The angular projection occupies fewer than $L/2$ sites and is a proper arc. It follows that the ordinary-site diameter of $U_0$ is at most $2k$.

In (7), at least one of $u,v$ lies in $U_0$. In (8), $U_0=U$, so both sites lie in $U_0$. In either event every cut edge is incident to an ordinary site within distance $2k$ of at least one specified site. For $k\geq L/2$, the entire ordinary cylinder has diameter less than $3L\leq6k$. In particular, (8) requires $k\geq r/16$, using a weakened constant for convenience.

We now bound the number of relevant dual cycles of length $k$. In the short-cut case, an ordinary starting face on the cycle has an incident site within distance $2k+2$ of one of $u,v$. The ordinary dual faces can be indexed by a site coordinate and face type (rectangle or triangle). Consequently there are at most $2(32k+5)^2$ such starting faces, a bound obtained by enclosing the two lattice neighborhoods in coordinate squares and allowing both face types. A cycle avoiding exceptional faces can be counted by walks of length $k$ with at most four choices per step. A short cycle cannot meet both free-end faces, because any path between these faces has length at least $m\geq L$. For a cycle through a single exceptional face, start at its first ordinary face, record the ordinary path, and record the two incidences with the exceptional face. Each incidence has at most four possibilities at the ordinary face. The number of cycles of both kinds is therefore at most $17\cdot2(32k+5)^2 4^k$.

For $k\geq L/2$ the number of dual faces is at most $2L^2+2L+2\leq8k^2+4k+2$. Count a cycle by its initial face and its successive edges. Each ordinary face contributes at most four choices, and each of the at most two exceptional faces is visited at most once before the cycle closes and contributes at most $L$ choices. The count is bounded by $(8k^2+4k+2)L^2 4^k$. Since $L\leq2k$ in this case, both the short- and long-cut counts are at most $A_0(k+1)^4 4^k$ for every $k\geq1$. A particular cut of size $k$ consists of $k$ distinct closed edges, with probability at most $q^k$. Summing over the counted cuts proves (7) and (8). $\square$

For the subsequent bounds, choose $q=8/K$ and set

$$C_0=\frac{A_0}{1-64q},\qquad \mu_0=\frac1{16}\log\frac1{64q},\qquad \epsilon=\frac{A_0 64q}{1-64q}<10^{-3}.\tag{9}$$

Since $(k+1)^4\leq16^k$ for $k\geq1$, the right-hand side of (7) is at most $\epsilon$, and that of (8) is at most $C_0e^{-\mu_0 r}$.

## 4. Exponential clustering of physical observables

### 4.1 Ising correlations for arbitrary supports

Represent the Ising field at the left end by edges of coupling $h$ to the vertex $w$, with its spin fixed to $+1$. In the Edwards–Sokal representation, the random-cluster measure has cluster weight $2$. Conditional on the open edges, all clusters except the one containing $w$ receive independent fair signs, while the cluster containing $w$ receives sign $+1$. The free-end Ising model has the same representation without a wired vertex. For an edge of coupling $J$, put $p=1-e^{-2J}$. Given all other bonds, the conditional opening probability is $p$ if its endpoints are already connected, and $p/[p+2(1-p)]$ otherwise. The same formula holds with one fixed-spin cluster, because merging two distinct clusters removes one independent sign. By (6) and $e^{-2h}=K^{-2}$, both conditional probabilities exceed $1-4/K$ for every edge used here. Averaging over unrevealed bonds preserves this bound. Sampling the bonds sequentially with independent uniform random variables therefore couples the random-cluster configuration to an independent Bernoulli configuration with opening probability $1-4/K$, contained in the former.

Let $\sigma,\tau$ be independent Ising configurations in the full cylinder. Use two independent copies of the preceding coupling. The intersection of the two Bernoulli configurations is itself independent bond percolation, with closing probability $1-(1-4/K)^2\leq8/K$. Every site connected to $w$ in the intersection has $\sigma_i=\tau_i=+1$. A nearest-neighbor path of disagreement sites, defined by $\sigma_i\ne\tau_i$, must lie in the complement of that wired open cluster. By (8)–(9) and the union bound, for any nonempty sets $S,T$ the probability of a disagreement component meeting both is at most

$$|S||T|C_0e^{-\mu_0\operatorname{dist}(S,T)}.\tag{10}$$

For complex-valued bounded functions $F,G$ of the spins on $S,T$, respectively, independence gives

$$\operatorname{Cov}(F,G)=\tfrac12\mathbb E[(F(\sigma)-F(\tau))(G(\sigma)-G(\tau))].\tag{11}$$

Here the covariance is bilinear, as appropriate to the connected quantum expectation of a product. Interchanging the spins of the two replicas on any union of connected disagreement components preserves their joint Gibbs weight. On an internal edge both spin pairs are interchanged; on an edge leaving the union the replicas agree at the exterior endpoint. The sum of the two boundary-field energies is also unchanged. On the event that no disagreement component meets both $S$ and $T$, interchange every disagreement component meeting $S$. The transformation is an involution, preserves that event and the Gibbs weight, reverses the sign of the first difference in (11), and leaves the second difference unchanged. This event therefore contributes zero to (11). Bounding the remaining integrand in absolute value and applying (10) yields

$$|\operatorname{Cov}(F,G)|\leq2\|F\|_\infty\|G\|_\infty |S||T| C_0e^{-\mu_0\operatorname{dist}(S,T)}.\tag{12}$$

### 4.2 Reduction of quantum correlations to Ising correlations

Let $P,Q$ be arbitrary physical operators supported on nonempty sets $X,Y$ of distance $r\geq3$. Write $E_X,E_Y$ for the edge sets crossing from $X,Y$ to their complements. These sets are disjoint and every such edge has an endpoint outside $X\cup Y$. The explicit physical record of virtual labels in (4) makes the following reduction exact.

Group the global PEPS vector by the joint label tuple $\ell$ on $E_X\cup E_Y$. For fixed $\ell$, all remaining contractions take place separately in $X$, $Y$, and $Z=\Lambda_L\setminus(X\cup Y)$. Thus the corresponding vector factors into unnormalized vectors $|v_X(\ell_X)\rangle\otimes|v_Y(\ell_Y)\rangle\otimes|v_Z(\ell)\rangle$. Complementary vectors $|v_Z(\ell)\rangle$ associated with distinct tuples are orthogonal, because the physical basis on $Z$ records the label of every crossing edge. Tracing out $Z$ therefore gives a convex mixture of products of normalized conditional pure states on $X$ and $Y$. Its weights are proportional to the products of the three squared norms, exactly the marginal probabilities of the crossing labels in the squared-amplitude distribution.

Let $f_X(\ell_X)$ and $g_Y(\ell_Y)$ denote the expectations of $P$ and $Q$ in those conditional states. Their absolute values are bounded by $\|P\|_{\rm op}$ and $\|Q\|_{\rm op}$, respectively, for Hermitian or non-Hermitian operators. The connected quantum expectation is the classical covariance of $f_X$ and $g_Y$ under the crossing-label distribution. Conditional on all spins, the two sets of crossing labels are independent. Their conditional expectations are consequently spin functions $F,G$ supported on the sets $S,T$ obtained by adjoining the nearest neighbors of $X,Y$, respectively. Their supremum norms are bounded by the same operator norms. Since $|S|\leq5|X|$, $|T|\leq5|Y|$, and $\operatorname{dist}(S,T)\geq r-2$, (12) gives (2) with

$$\mu=\mu_0,\qquad C=50C_0 e^{2\mu_0}.\tag{13}$$

For $r\leq2$ the bound follows from the elementary estimate $2\|P\|_{\rm op}\|Q\|_{\rm op}$, since $|X|,|Y|\geq1$ and the chosen $C$ obeys $Ce^{-2\mu_0}\geq2$. This proves the required clustering for every cylinder size, including operators on its end sites.

## 5. Nonlocality of the boundary logarithms

### 5.1 A finite mixed difference at arbitrary separation

Both Gram matrices are diagonal in the common cut basis: distinct cut configurations have orthogonal images, because the physical basis at the cut explicitly records each virtual label. The diagonal weight of $G_B$ for a cut configuration $b=(b_y)_{y\in\mathbb Z/L\mathbb Z}$ is, up to a positive factor independent of $b$, the Ising partition function on $\Lambda_{L,L}$ with left boundary factors $b_{b_y}(s_y)$ as defined in (4) and a free right end. In this expression $s_y$ denotes the spin at the leftmost column of $B$ at coordinate $y$.

Take the cut configuration with label $2$ everywhere. Its left boundary factors are all unity, so the associated Ising law has zero field at both ends. Choose distinct cut positions $i,j$. For $a,b\in\{0,1\}$, let $Z_{ab}$ denote the partition function obtained by changing the label at $i$ from $2$ to $0$ when $a=1$, and similarly at $j$ when $b=1$. Each changed label supplies a factor $e^{hs_i}$ or $e^{hs_j}$. Spin-flip symmetry gives

$$\frac{Z_{10}}{Z_{00}}=\frac{Z_{01}}{Z_{00}}=\cosh h,\qquad
\frac{Z_{11}}{Z_{00}}=\cosh^2 h+\sinh^2 h\,\langle s_i s_j\rangle_{\rm free}.\tag{14}$$

In the free-end Edwards–Sokal representation the spin correlation equals the probability that $i,j$ lie in the same open cluster. The random-cluster domination from Section 4.1 and the free-end bound (7) imply $\langle s_i s_j\rangle_{\rm free}\geq1-\epsilon>0.999$. Consequently,

$$\Delta_{ij}:=\log\frac{Z_{11}Z_{00}}{Z_{10}Z_{01}}=\log\left(1+\tanh^2 h\,\langle s_i s_j\rangle_{\rm free}\right)>\log(1.99).\tag{15}$$

The final inequality follows from $\tanh h=(K^2-1)/(K^2+1)$ and $K=10^{12}$. It holds for every $L\geq3$ and every distinct pair, including pairs separated by $\lfloor L/2\rfloor$.

### 5.2 Consequence for every Hermitian interaction decomposition

For any operator $O$ on the cut, define its mixed difference by taking its four diagonal expectations on the product configurations in Section 5.1, with signs $+,-,-,+$ for $11,10,01,00$, respectively. Denote this linear functional by $\mathcal D_{ij}(O)$. If the support of $O$ omits either position, its mixed difference is zero. In all cases $|\mathcal D_{ij}(O)|\leq4\|O\|_{\rm op}$. In particular, this holds for nondiagonal interactions as well.

The diagonal entries of $\log G_B$ are logarithms of the corresponding positive partition functions, up to an additive constant. By (15), $\mathcal D_{ij}(\log G_B)=\Delta_{ij}$. For any decomposition as in (1), linearity and the cancellation of terms missing either position give

$$\log(1.99)<\left|\mathcal D_{ij}(\log G_B)\right|
\leq4\sum_{X\supseteq\{i,j\}}\|\Phi_L(X)\|_{\rm op}
\leq4 f(\operatorname{dist}(i,j)).\tag{16}$$

For every positive integer $r$, choose $L\geq\max(3,2r)$ and cut positions at distance $r$. This establishes (3) for $G_B$.

### 5.3 The virtual entanglement Hamiltonian

On the left half the same two changes of cut labels multiply the boundary factors by $a_0(s)/a_2(s)=1$. Thus its four Gram weights are exactly equal. Since $G_A,G_B$ are positive diagonal matrices in the common basis, $\rho_\partial=G_AG_B/\operatorname{Tr}(G_AG_B)$. The logarithm is the sum of the two Gram logarithms minus a scalar. The left Gram contribution and the scalar cancel under $\mathcal D_{ij}$, so

$$\mathcal D_{ij}(H_\partial)=-\Delta_{ij}.\tag{17}$$

The absolute value has the same strictly positive lower bound (15). Applying (16) to $\log\rho_\partial$ proves (3) for the second family and completes the theorem. $\square$

## 6. Physical interpretation

The boundary conditions select the magnetic phase of the classical Ising model associated with the PEPS norm. The field on the left end favors positive magnetization throughout the full cylinder at the chosen low temperature. Excitations that separate distant physical regions from the positive phase require closed percolation cuts of increasing length, which accounts for the uniform exponential decay of connected correlations.

The right-half Gram matrix samples partition functions with different magnetic fields on the virtual cut. The configuration consisting entirely of label $2$ removes the left boundary field from the right half. Its finite-volume spin law is symmetric and has strong correlations between widely separated boundary sites, as quantified by (14)–(15). Two changes of virtual labels introduce local fields that favor the same magnetized phase. Their combined free-energy response remains of order one even when their separation increases with the circumference. The entanglement Hamiltonian inherits this response because the same label changes leave the left-half Gram weights invariant.

The operator-norm locality condition controls the effective Hamiltonian on every cut configuration. The configuration restoring phase coexistence has positive weight by injectivity, and its mixed free-energy difference forces a nonvanishing interaction tail. This mechanism is related to the dependence on conditioning configurations in non-Gibbsian projections of low-temperature Ising measures [4]. In the PEPS setting, the explicit finite-cylinder construction realizes this mechanism for a fixed site-injective tensor and arbitrary supported physical observables. It addresses the implication from physical exponential clustering to locality of virtual boundary logarithms, a question associated with the bulk-boundary relations developed in [1–3].

## References

1. J. Dubail, N. Read, and E. H. Rezayi, *Edge state inner products and real-space entanglement spectrum of trial quantum Hall states*, Phys. Rev. B **86**, 245310 (2012). https://doi.org/10.1103/PhysRevB.86.245310 ; https://arxiv.org/abs/1207.7119.
2. J. I. Cirac, D. Poilblanc, N. Schuch, and F. Verstraete, *Entanglement spectrum and boundary theories with projected entangled-pair states*, Phys. Rev. B **83**, 245134 (2011). https://doi.org/10.1103/PhysRevB.83.245134 ; https://arxiv.org/abs/1103.3427.
3. M. J. Kastoryano, A. Lucia, and D. Pérez-García, *Locality at the Boundary Implies Gap in the Bulk for 2D PEPS*, Commun. Math. Phys. **366**, 895–926 (2019). https://doi.org/10.1007/s00220-019-03404-9 ; https://arxiv.org/abs/1709.07691.
4. A. C. D. van Enter and S. Shlosman, *The Schonmann projection: How Gibbsian is it?*, Ann. Inst. Henri Poincaré Probab. Statist. **60** (2024). https://doi.org/10.1214/22-AIHP1266 ; https://arxiv.org/abs/2102.10622.
5. Physics Commons, PC-7037, *Local boundary metrics and entanglement Hamiltonians in short-range-correlated tensor product states*. https://openrsi.foundation/openrsi-physics/#commons/p/PC-7037.
