# Fixed-charge topology and physical stacking

Take a finite-range, charge-conserving fermion Hamiltonian on a three-torus of lengths $L=(L_x,L_y,L_z)$, volume $V$, seam twists $\theta$, charge $N_L$ and spectral reference $E_L$. Write $F_L(\theta)=H_{L,N_L}(\theta)-E_L I$. A point gap means that the spectrum avoids a disk of fixed positive radius about this reference, uniformly in size, twist and path parameter.

A physical stack of $m$ independent layers is the sum of their Fock Hamiltonians in total charge $mN_L$, with a common twist and additive reference $mE_L$. The particles need not be equally distributed across the layers. The three-twist winding is invariant under local paths that preserve the gap. At fixed half filling, two free integers can have the same many-body integer, while two representatives of one single-layer class can have different many-body windings after physical doubling. In the latter comparison both the one-body and single-layer gaps remain open along the one-layer path. For a compatible interacting realization with a robust surface signature, see [the surface construction](surface.md). [The all-charge estimates](all_charges.md) establish a common-reference periodic gap simultaneously in every sector.

## 2. The twist obstruction and its normalization

Orient momenta and twists by $(x,y,z)$ and let a forward step have symbol $e^{ik_j}$. For an invertible matrix family on the three-torus put

$$
W(F)=\frac{1}{24\pi^2}\int \mathrm{tr}\big[(F^{-1}dF)^{\wedge3}\big].
$$

For a smooth path of invertibles, the derivative of the cubic form is $3d\,\mathrm{tr}[F^{-1}\partial_s F(F^{-1}dF)^{\wedge2}]$. The integral is unchanged, also for continuous homotopies by approximation on compact parameter sets. The cubic form of a product differs from the sum by an exact term: writing $X=F^{-1}dF$ and $Y=dG\,G^{-1}$ leaves cross terms $3\,\mathrm{tr}(X^2Y+XY^2)=-3d\,\mathrm{tr}(XY)$. Thus changes of basis, including momentum gauges lifted to a cover, preserve the integral. Direct sums add. No interpolation within local Hamiltonians is needed when computing the integer by invertible matrix homotopies; an actual assertion of connectivity below always uses a local path.

For completeness, polar deformation retracts to the unitary group. Multiplying by a single diagonal inverse determinant contributes zero to $W$ and reduces the map to $SU(d)$. For $d>2$ the last column maps a three-dimensional complex into the sphere $S^{2d-1}$ and is null-homotopic; lift this contraction along the orthonormal-frame bundle to reduce successively to $SU(2)$. Equivalently one contracts over a punctured sphere, since a smooth three-dimensional image misses a point. For $d=1$ the cubic form is zero. On $SU(2)$ write the unit quaternion as $u I+i v\cdot\sigma$; at the north pole the trace form is $12\,dv_x\wedge dv_y\wedge dv_z$. By left invariance the normalized form integrates to one on the unit three-sphere. Hence $W$ is the signed degree there and is integer-valued in general. The three ordinary determinant windings on coordinate circles give the weak integers.

Nonzero $W(F_L)$ at any size forbids a path to a family of different $W$ at that same size, sector and reference. No division by $V$ is part of this general statement. Application to a family with a volume factor must exhibit the factor explicitly.

## 3. The original free integer and physical doubling

### 3.1 A single mobile doublet

Take $K=1$ to compare different free integers at the same many-body winding, or $K=2$ to compare two-copy stacks. Let $R\ge1$ and specify integers $n\ne0$ and $p_K$ of absolute value at most $R$. In the $K=2$ case put $p_3=0$ for the unused target. Set

$$
M=(K+1)R,\qquad \delta=\frac{1}{100K},\qquad
\beta=\frac{\delta^2}{128},\qquad \alpha=1-6\delta .
$$

There are two filled atomic orbitals of energy $-\alpha$ and two mobile orbitals per cell. The single-layer prescribed sector and reference are

$$
N=2V,\qquad E_V=-2V\alpha+1/K .
$$

This is exact half filling. For the mobile doublet we construct a finite-range symbol $h(k)$ whose winding at the one-body origin is $n$ and whose winding about the energies

$$
t_m=m/K-\alpha\quad (K\le m\le2K-1)
$$

is $p_m$. For the physical systems considered below the target used is $t_K$. Call the additional one-body target $t_*=0$. Consecutive targets are separated by at least $6\delta$.

Split $2M$ grid nodes $x_j=\pi j/M$ into $K+1$ consecutive groups of $2R$, one group for each target in increasing order. Within the group for a target $t$ with prescribed integer $b$, select its first $b$ even nodes if $b>0$, its first $|b|$ odd nodes if $b<0$, and none if $b=0$. At those nodes put $q_j=t+\delta$ and at other nodes of that same group put $q_j=t-\delta$. The interpolant

$$
q(x)=\sum_{j=0}^{2M-1}q_j
\left|\frac{1}{2M}\sum_{\ell=0}^{2M-1}e^{i\ell(x-x_j)}\right|^2
$$

has degree at most $2M-1$. Its nonnegative weights sum to one by Fourier orthogonality and give the prescribed nodal values. Its range is inside $[-\delta,1]$. Also $|q'|\le4M$: the weights are squared coordinates of a unit vector in a Fourier basis, and the vector $(e^{i\ell x}/\sqrt{2M})_\ell$ has derivative of norm at most $2M$.

Use Pauli matrices and the matrix unit $e_{21}$ to define

$$
h(k)=\big[q(k_x)+\delta(-2+\cos k_y+\cos k_z)\big]I
+i\delta\big(\sin(Mk_x)\sigma_x+\sin k_y\sigma_y+\sin k_z\sigma_z\big)
+\beta e_{21}.
$$

The triangular term makes the coincident eigenvalues at the sine-zero momenta defective. All Hamiltonians here have finite hopping range bounded at fixed $K,R$ independently of $L$. Twists apply also to hops spanning a seam more than once, with the corresponding power of its phase.

### 3.2 Gap and signed degree at every target

Consider any target $t$. Without the triangular term, $h-tI$ is a real quaternion, with both singular values equal to its Euclidean norm. If one sine has absolute value at least $\delta/32$, this gives margin $\delta^2/32$. Otherwise the distance of $k_x$ to a node is at most $\pi\delta/(64M)$; each of $k_y,k_z$ is within $\pi\delta/64$ of 0 or $\pi$ modulo $2\pi$. Hence $q$ differs from its nodal value by at most $\pi\delta/16<\delta/4$, and both cosine terms together change the scalar part by less than $\delta/8$. At the nodes and corners the possible scalar values before subtraction are $q_j,q_j-2\delta,q_j-4\delta$. Each differs from $t$ by at least $\delta$, using the target separation. This proves the first margin globally. Turning on the triangular term still leaves at least $3\delta^2/128$. The unperturbed determinant is positive real, so every weak winding at every target is zero. The atomic doublet adds none at zero.

For the strong winding count north-pole preimages of the normalized quaternion at $t$. At $(x_j,\ell\pi,r\pi)$, $\ell,r\in\{0,1\}$, the value is north precisely when $q_j-2\delta(\ell+r)>t$. Its local sign is $(-1)^{j+\ell+r}$. A group with lower target contributes none. A group with higher target contributes all four corners at each node and the four signs cancel. In the group for $t$ only selected nodes contribute, each at $\ell=r=0$. Their signed sum is exactly $b$. Homotopy restores the triangular term. This proves the prescribed windings using the same two mobile orbitals at all energies.

### 3.3 Exact physical stack, including all particle allocations

Take $m$ identical independent copies, $1\le m\le K$. The total charge is $2mV$, exactly half filling in $4mV$ orbitals. Subtract $mE_V$. In the full sector, $j$ holes in the atomic orbitals imply **exactly** $j$ mobile particles, without fixing any layer's charge. The mobile one-body Hermitian lower bound is $-5\delta-\beta$. The vacuum block is $-m/K$, and the Hermitian part in any $j\ge2$ block is at least

$$
j(1-11\delta-\beta)-m/K\ \ge\
2(1-11\delta-\beta)-(2-1/K)>77\delta.
$$

At $j=1$ the remaining matrix is

$$
I_{2mV}\otimes\left[\bigoplus_{a=1}^{m}
(h_L(\theta)-(m/K-\alpha)I)\right].
$$

The identity counts the possible atomic holes, with no flux dependence. The mobile particle can be on any layer. The formula follows in the orthonormal basis obtained by removing a specified atomic fermion and then creating the mobile fermion on that background; all even mobile hopping operators commute through the hole. If $m<K$, the real part is at least $1-m/K-11\delta-\beta>88\delta$. Otherwise the target is precisely $t_m$ and Section 3.2 applies. Thus all these endpoints have a **common uniform singular margin** greater than $\delta^2/64$, at every size and twist and every indicated power.

Strictly positive real-part blocks contract to the identity through invertibles and the vacuum is constant. For a single copy of the mobile matrix, lift each twist to its $L_i$-fold cover. There the $V$ Bloch sheets $k_i=(2\pi s_i+\theta_i)/L_i$ give a global decomposition, and every sheet traverses the Bloch torus once. The cover degree $V$ cancels the sum over sheets, leaving exactly the signed Bloch winding on the original twist torus. The weak integers similarly vanish. Including the holes and layer choices gives the raw **many-body** result

$$
W(F_L^{(m)})=
\begin{cases}
0,&1\le m<K,\\
2m^2 V\,p_m,&m=K .
\end{cases}
$$

This multiplicity is physical. Restricting to the separately fixed half-filled sector in every layer would give a different counting problem.

### 3.4 Two comparisons

At fixed $K,R$ compare any two choices of the integers. At $m<K$ interpolate the $q_j$ linearly; the real-part estimates suffice through the path. At $m\ge K$, unequal $p_m$ obstruct even unrestricted invertible homotopy. For equal $p_m$, the group assigned to $m$ is unchanged by the canonical selection. Every other group remains within $\delta$ of its own target as the nodal values are interpolated linearly. The nodal separation estimate in Section 3.2 therefore holds everywhere for the **chosen** target $t_m$, with the same derivative bound. The other estimates are unchanged. This proves connectivity by an actual finite-range physical path. A nonnegative onsite term

$$
s(1-s)\sum_{x,a}n_{x,a,1}n_{x,a,2}
$$

can be included along this path, where $a$ labels layers and $1,2$ are mobile orbitals. It vanishes for $j\le1$ and improves the high-block bound. The paths can therefore contain genuine local interactions. For $K\ge2$, fixing $n$ also keeps the one-body reference at zero gapped through the single-layer path.

Several distinctions follow.

- At $K=1$ the single-layer sector distinguishes $p_1$, independently of $n$. For any two nonzero free integers choose a common $R$ and equal $p_1$; the two endpoints are connected at the same half filling and reference, even when $p_1\ne0$. The path is allowed to close the initial **one-body** gap while keeping the stipulated **many-body** gap. Conversely, fixed $n$ and different $p_1$ give disconnected systems. In this family an aligned choice $p_1=n$ yields $W=2Vn$; the factor has just been derived, not postulated as universal normalization.
- Already at $K=2$, $R=1$, take $(n,p_2,p_3)=(1,1,0)$ and $(1,0,0)$. They are connected at one copy, even preserving the free gap, and their two-copy endpoints both satisfy the uniform gap. Their raw two-copy integers are $8V$ and 0. Thus no product of **single-layer path classes** can assign the actual physical double a unique gapped path class, even if one only compares gapped doubles.
