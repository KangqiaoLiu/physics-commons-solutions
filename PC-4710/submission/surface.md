# A local termination switches the side of the surface eigenbundle in an interacting exceptional topological insulator

## Result

When a charged particle reaches the surface, it can create a neutral particle–hole pair and continue along a new propagation channel. The pair stays at the surface. Its energy can compensate for the energy of a band that lies far outside the bulk point gap. Choosing which of two opposite channels to activate changes whether the surface supports right eigenvectors or only adjoint eigenvectors.

**Theorem.** For every nonzero integer $n$ there is a three-dimensional, finite-range, particle-number-conserving fermion Hamiltonian with ten orbitals per cell, volume $V$, particle number $N=2V+1$ and reference energy $E_V=-40V$. The limiting filling is $1/5$. It admits a path from a quadratic exceptional topological insulator (ETI) to a model with onsite interactions, keeping the entire closed disk of radius $1/4$ about $E_V$ free of periodic many-body spectrum at every twist and size. Its strong charge-twist winding is $n$, equal to the initial Bloch winding, and all weak windings vanish.

Open the longitudinal direction at $z=0$ and keep a finite periodic transverse section of $A=L_x L_y$ cells with two twists. Use the net-charge-one sector above the specified filled atomic sea and measure energy relative to that sea. For every $|E|\le 1/4$, the two onsite terminations of the **same** periodic Hamiltonian have the following properties. Here a left vector is an adjoint ket at $\bar E$.

| Termination | Dimension of right kernel | Dimension of left kernel | First Chern number of the nonempty bundle over the twists |
| --- | ---: | ---: | ---: |
| Forward channel | 0 | $4A^2$ | $n$ |
| Backward channel | $4A^2$ | 0 | $-n$ |

In both cases the shifted half-cylinder operator is Fredholm, so this is a gap in its Fredholm essential spectrum. The disk lies in the residual spectrum for the forward termination and in the point spectrum for the backward termination. Exponential localization in depth and the estimates below are uniform in transverse size. Fredholmness here concerns each fixed finite transverse section. The conclusion survives sufficiently small finite-range perturbations with the local vacuum property specified in Section 6.

This supplies a robust surface signature for an interacting family and rules out deducing right eigenstates from the periodic strong and weak windings together with the open Fredholm gap. The winding comparison under physical stacking is established separately in the [stacking proof](stacking.md).

## 1. Periodic Hamiltonian

Each cell has five doublets $a,d^+,d^-,b,f$ of spinless fermions. The subscript $\sigma=1,2$ labels the two orbitals of a doublet. The reference sea fills both $f$ orbitals and leaves the others empty. The mobile doublets are $a,d^+,d^-$. For each cell and orbital index write $n_h=1-f^\dagger f$ for a hole and $n_b=b^\dagger b$ for a particle in the other atomic doublet. A matched pair has $n_b=n_h=1$.

Use the Bloch convention in which a forward step has symbol $e^{ik_j}$, with a phase $e^{i\theta_j}$ at the periodic seam in direction $j$. With Pauli matrices $\sigma_j$ and the matrix unit $e_{21}$, the active symbol is

$$
h_n(k)=(-2+\cos(nk_x)+\cos k_y+\cos k_z)I
+i(\sin(nk_x)\sigma_x+\sin k_y\sigma_y+\sin k_z\sigma_z)+\beta e_{21},
\qquad \beta=1/50.
$$

The $d^\pm$ symbols are $(\Omega_\pm+e^{\pm ik_z})I$ with $\Omega_+=20$ and $\Omega_-=31$. The atomic energies are $M=10$ for $b$ and $-\Delta=-20$ for $f$. Add the onsite term

$$
-i s\Gamma\sum_{x,\sigma}(n_h+n_b-n_h n_b),\qquad \Gamma=20,\quad 0\le s\le1,
$$

where $x$ ranges over all cells. This is a density interaction in the physical fermions. Each seam phase couples to physical charge. Subtracting $E_V$ gives the relative operator, whose energy variable is $E$; write $\rho=1/4$ for the chosen disk radius.

For a smooth, invertible matrix family $F$ on the oriented three-torus define

$$
W_3(F)=\frac{1}{24\pi^2}\int \mathrm{tr}\big[(F^{-1}dF)^{\wedge 3}\big].
$$

The weak windings are the windings of $\det F$ on coordinate circles. Both integrals are invariant under gapped paths. For the cubic integral, differentiating along a smooth path gives the exterior derivative of $3\,\mathrm{tr}(F^{-1}\partial_s F\,(F^{-1}dF)^{\wedge 2})$ inside the integral; continuous paths may be uniformly smoothed in the open set of invertible matrices. Direct sums add and a smooth global change of basis leaves the integral unchanged, since the cubic forms for a product and the sum for its two factors differ by an exact form.

At $\beta=0$ the squared singular values of the quaternionic symbol are

$$
(-2+c_x+c_y+c_z)^2+3-c_x^2-c_y^2-c_z^2,
\quad (c_x,c_y,c_z)=(\cos(nk_x),\cos k_y,\cos k_z).
$$

This is affine separately in each cosine. The cube vertices give extrema 1 and 25. Thus throughout the indicated $\beta$ interpolation, $\|h_n\|\le B=5.02$ and the minimum singular value is at least $0.98$. At $\beta=0$ the normalized quaternion $aI+i v\cdot\sigma$ maps into the unit three-sphere. Its normalized cubic form is the volume form divided by $2\pi^2$: at the north pole the unnormalized trace is $12\,dv_x\,dv_y\,dv_z$, and left multiplication preserves the form. The north pole has $|n|$ regular preimages with positive cosines and local sign $\mathrm{sgn}(n)$ in $(k_x,k_y,k_z)$ orientation. Thus $W_3=n$. Its determinant is positive before the triangular perturbation. All additional bands contract within invertibles, so the initial Bloch weak windings vanish.

The **entire** periodic charge sector splits according to the number $j$ of holes. There are $j+1$ particles outside $f$. If $j\ge1$, the Hermitian part of the relative Hamiltonian is bounded below by $\Delta j-B(j+1)\ge 9.96$. The onsite loss leaves this bound unchanged. For $j=0$ the $b$ and $d^\pm$ blocks have real part at least 10 and 19, respectively. The remaining block is precisely the twisted one-particle $a$ Hamiltonian. These estimates give a uniform singular margin of at least $0.98-\rho=0.73$ on the shifted full sector. All blocks with strictly positive real part contract to the identity for the purpose of evaluating winding.

To integrate on the twist torus, lift each twist circle to its $L_j$-fold cover. The plane waves with momenta $k_j=(2\pi q_j+\theta_j)/L_j$ and amplitudes proportional to $e^{-ik_j x_j}$ form a global basis there. The $V$ momentum sheets each traverse the Bloch torus once, while the lift multiplies the original integral by $V$. The two factors cancel. The same covering argument for determinants gives zero weak windings. This also proves that two different integers in this family cannot be connected at the same size, sector and reference by any path of invertible twisted matrices, including paths obtained from local interactions.

## 2. The two terminations and the full charge sector

Set $s=1$. On the half-cylinder $z=0,1,\ldots$ use the Hilbert completion of the finite-excitation configurations above the same product sea with net charge one. The forward shift is $S|z\rangle=|z+1\rangle$. A termination $\tau\in\{+,-\}$ makes the following changes only at $z=0$. It adds $-(\Delta+\Omega_\tau+M)n_h$, changes the onsite loss to $-i\Gamma(n_b-n_h)^2$, and adds the Hermitian conversion

$$
g(b^\dagger d^{\tau\dagger} f a+a^\dagger f^\dagger d^\tau b),\qquad g=1/10,
$$

at each face site and orbital index. All terms preserve physical charge, are invariant under the onsite charge phase and vanish on the reference sea after subtraction of its energy. A matched surface pair contributes $-\Omega_\tau$ and has zero loss.

At every site and orbital index $v=n_b-n_h$ is conserved. The two atomic occupations in the interior are separately conserved. Let $U$ count unmatched tags ($|v|=1$), $I$ count matched interior pairs, $p$ count matched face pairs, $K=U+I$, and $m$ count mobile particles. Then

$$
m=1-\sum v\le1+K,\qquad c=p-N_{d^\tau}
$$

are conserved, as is $N_{d^{-\tau}}$. The label $p$ itself can change. Fix the conserved labels and interior occupations. On each such block the operator is bounded for finite $A$; Section 5 addresses the direct sum. For $K\ge1$ the tag loss is exactly $-i\Gamma K$ and the absolute imaginary contribution of mobile hopping is at most $Bm$. The conversion is Hermitian. Thus the negative imaginary part of $H_\tau-E$ is at least $(\Gamma-2B-\rho)K=9.71K$. The opposite sign applies to its adjoint. Lower bounds on both sides give closed range and zero cokernel, hence invertibility.

For $K=0$ there is one mobile particle. If it is of the unselected type $d^{-\tau}$ it is decoupled. The distance of its center $\Omega_{-\tau}-p\Omega_\tau$ from zero is at least 9 for nonnegative integer $p$ (minima 9 and 11 for the two choices). Its hopping has norm one. In the $a,d^\tau$ blocks the paired and mobile onsite terms produce the scalar $-\Omega_\tau c$. The conversion is a matching of norm $g$: a face $a$ can create only its own tag, which fixes the reverse transition. Hence $c\ge1$ has residual at least $\Omega_\tau c-B-g-\rho$. For $c=-1$ there is a detached selected particle at positive center $\Omega_\tau$.

The remaining block has $K=c=N_{d^{-\tau}}=0$. It consists of $a$ with no tag and $d^\tau$ with a single face tag. A tag has $2A$ possible locations including its orbital index, and the particle has $2A$ independent choices of vertical line. There are therefore $4A^2$ shift channels. Only the $2A$ matching channels couple to the active particle. In a basis formed by creating the mobile particle on a fixed tag background, the fermionic sign of each matching link is removed by one constant channel phase. With $P$ restricting the active vector to its first layer and $J$ embedding these coordinates at the heads of the matching lines, the block is

$$
\begin{pmatrix}
h_{n,+} & gP^\dagger J^\dagger\\
gJP & S_\tau
\end{pmatrix},
\qquad S_+=\bigoplus S,\quad S_-=\bigoplus S^\dagger .
$$

Here $h_{n,+}$ denotes the half-cylinder compression, and $H_\tau$ denotes the full relative operator. The independent tag and line choices are physical states in the original charge sector.

## 3. The excluded side and the Fredholm disk

For the forward termination write $(r_a,r_d)=(H_+-E)(u,d)$ in this last block. A cokernel vector of $S-E$ has entries $\ell_z=\bar E^z$, with head 1. Pairing the shifted channel equations with $\ell$ on every matching line gives

$$
\|Pu\|\le p_*\|r_d\|,\quad p_*=\frac{1}{g\sqrt{1-\rho^2}},
\qquad
\|d\|\le d_*\|r_d\|,\quad d_*=\frac{1+g p_*}{1-\rho}.
$$

The second inequality uses the isometry of $S$. Extending $u$ by zero across the cut adds an output of norm at most $B\|Pu\|$, since the longitudinal range is one. The full-line singular margin gives

$$
(0.98-\rho)\|u\|\le \|r_a\|+g\|d\|+B\|Pu\| .
$$

Consequently, with $u_*=(1+gd_*+Bp_*)/(0.98-\rho)$, the residual on a unit vector is bounded below by $(u_*^2+d_*^2)^{-1/2}>0.0137$. The same calculation applies to $H_-^\dagger-\bar E$: now the selected shift is forward in the adjoint equation and the full-line adjoint has the same margin. This excludes the right kernel for $+$ and the left kernel for $-$.

At fixed finite section, compressing the full-line inverse gives a parametrix for $h_{n,+}-E$ with finite-rank errors, since cross-cut hopping is finite rank. Its index is zero. Indeed every transverse momentum can be moved continuously to zero while preserving this parametrix, and $E,\beta$ can be moved to zero as well. At that point the two active components are $S$ and $S^\dagger$, with opposite indices. Each selected channel adds $-1$ for $+$ or $+1$ for $-$, by the preceding shift calculation and its adjoint. The coupling has finite rank in this block. The other blocks have uniformly bounded inverses as detailed below. This proves Fredholm index $-4A^2$ or $+4A^2$ and, with the excluded kernels, the dimension claims. In particular the forward range is closed and proper, and the backward operator is onto.

The change of termination is local in physical space but noncompact in the full many-body sector. Keep one matched face pair and send the spectator particle to successively more distant layers. The energy difference on these orthogonal vectors has magnitude 11 and the conversion vanishes. The same difference after excitation-number scaling has magnitude $11/4$. This explains how a local change can reverse the index even though the matching coupling within a given resonant block is finite rank.

## 4. Which eigenspace carries the Chern number?

For the orthogonal projector $\Pi$ onto a bundle of kets use

$$
C(\Pi)=\frac{1}{2\pi i}\int_{\mathbb T^2}\mathrm{tr}(\Pi\,d\Pi\wedge d\Pi)
$$

with orientation $(\theta_x,\theta_y)$. By the kernel bounds and dimension calculation we may deform $E$ and $\beta$ to zero while computing this integer. In the surviving equation the spectator lines have the backward shift. Their unmatched head values are free, and their matching heads are uniquely fixed by the two active face equations per transverse cell. Their next values are fixed by the conversion and all later values vanish at $E=0$. Thus they impose no further constraint on the active component away from the first layer.

At a transverse momentum put $\delta=-2+\cos(nk_x)+\cos k_y$, $f=i\sin(nk_x)+\sin k_y$ (here $f$ is a complex number). For the forward adjoint and, after exchanging spin labels, the backward right equation, the two components away from the face satisfy

$$
(S^\dagger+\delta)u_+ + b u_-=0,\qquad
c' u_+ +(S+\delta)u_-=0 ,
$$

where $c'=\bar f$ for the former and $c'=f$ for the latter, and $b=-\overline{c'}$. The amplitude $u_+(0)$ is free. For $z\ge0$ the remaining vector $(u_+(z+1),u_-(z))$ has decaying solutions with initial values on a line, determined by

$$
\begin{pmatrix}
\lambda+\delta& b\lambda\\ c'&1+\delta\lambda
\end{pmatrix}v=0,\qquad
\delta\lambda^2+(1+\delta^2+|f|^2)\lambda+\delta=0 .
$$

Indeed, for $\delta\ne0$ the recurrence is a two-dimensional transfer equation with reciprocal roots off the unit circle by the full-line gap. Exactly one root has modulus below one. For $\delta=0$ both sines vanish and only the initial direction $[1:0]$ survives, with subsequent vectors zero. The inside root and line extend continuously there, as follows from the simple finite root and the rank-one matrix at $\lambda=0$.

In the chart $[1:w]$ the Chern form of this line is $d\bar w\wedge dw/(2\pi i(1+|w|^2)^2)$, of integral one on the complex projective line. The value $[1:0]$ occurs only where $c'=0$ and $\delta=0$, since at the other sine-zero corners $\delta=-2,-4$ the stable line is $[0:1]$. Near each preimage $w=-c'/(1+\delta\lambda)$ has linearization $-k_y+i n\,\delta k_x$ for the forward adjoint and its conjugate for the backward right equation. Here $\delta k_x$ is displacement from that preimage. Summing the oriented local degrees gives $n$ and $-n$. The free first amplitudes and unmatched heads form trivial summands, and recovering all other components by the recurrence is a bundle isomorphism. The transverse momentum cover contributes $A$ sheets and has degree $A$, as for the bulk. The same signed integers therefore hold in the physical cut gauge. With kernel minus cokernel convention the family index has first Chern number $-n$ in both cases.

## 5. Domain and a uniform bound on the correct side

Let $D=1+N_{\rm exc}$ count all mobile particles, $b$ particles and holes, plus one. It is diagonal in configurations; its domain consists of vectors with square-summable coefficients after multiplying by this weight. For $K\ge1$,

$$
D=1+m+U+2I+2p\le 8K+2\max(c,0),
$$

since $p\le\max(c,0)+m$ and $m\le1+K$. The real part of the energy is bounded above by $-\Omega_\tau c+110K$. Indeed the nonpaired-face and interior tags contribute at most $30K$ to the upper bound, and the remaining mobile, conversion and reference contributions have upper bound $(31+B+1+g)m+\rho$. To see the conversion bound $gm$, each onsite term of norm $g$ is supported on both sides by the projector onto at least one mobile excitation at that orbital index. The sum of these projectors is bounded by $m$.

For $c\ge11K$ the negative real part now has magnitude at least $10c$ and $D_{\max}\le3c$ in the block. Otherwise the raw residual is at least $9.71K$ and $D_{\max}\le30K$. For $K=0$ and a selected or active particle at $c\ge1$, $D_{\max}\le6c$ suffices. The isolated unselected blocks have $D=2+2p$, residual at least $7.75$ up to $p=3$, and at least $20p-31-1-\rho$ thereafter. In the resonant block $D_{\max}=4$. The detached selected particle at $c=-1$ has $D=2$.

In each nonresonant block these raw residual bounds apply to the operator and its adjoint. All operators are uniformly bounded relative to $D$: the diagonal onsite terms grow at most linearly in the occupations and the hopping and conversion norms are bounded by a fixed multiple of $m$. On the resonant block both the operator and $D$ are bounded. The blockwise upper and lower estimates therefore show that both closed operators have domain $\mathcal D(D)$, with the graph norm equivalent to $\|D\psi\|$. Finite block cutoffs followed by finite-support approximation in each bounded block give a core. This proves also the direct-sum inverse assertion used in Section 3.

Define the bounded operator $T_\tau=(H_\tau-E)D^{-1}$. On a block with raw lower bound $r$, inserting $D^{-1}$ on either side gives lower bound $r/D_{\max}$. In particular, for every vector $w$,

$$
\|T_+ w\|\ge c_0\|w\|,\qquad
\|T_-^\dagger w\|\ge c_0\|w\|,\qquad c_0=3/1000 .
$$

The second bound uses **left** multiplication by $D^{-1}$ on the block adjoint. The resonant estimate alone gives $0.0137/4>c_0$. Since $D^{-1}$ maps onto the graph domain, $\ker T_\tau^\dagger$ is the orthogonal complement of the physical range. For a right kernel the bijection to physical vectors is $w\mapsto D^{-1}w$.

## 6. Perturbations and depth localization

Suppose a finite-range charge-conserving perturbation $V'$ depends continuously on the parallel twists in the scaled norm, its local terms annihilate the local excitation vacuum from both sides, and

$$
\|V'D^{-1}\|<c_0/4=3/4000
$$

uniformly on the open geometry. The base model keeps the periodic bulk unchanged between terminations; if a perturbation also changes the bulk, its periodic point gap must be preserved separately. For example $\|V'_{\rm per}D^{-1}\|<3/4000$ suffices for the same family: on $j$-hole blocks $D=2j+2$ and Section 1 gives a larger scaled margin in every block.

An explicit local sufficient condition is as follows. Write $V'=\sum_X V'_X$, $\|V'_X\|\le\epsilon$, with at most $z_0$ supports per cell and changes in excitation number at most $J_0$. The two-sided condition gives $V'_X=P_X V'_X P_X$ for the projector onto a local excitation and $\sum P_X\le z_0 N_{\rm exc}$. Cauchy–Schwarz bounds $\|D^{-1/2}V'D^{-1/2}\|$ by $z_0\epsilon$. Resolving into the $2J_0+1$ possible excitation-number differences gives

$$
\|V'D^{-1}\|\le(2J_0+1)\sqrt{1+J_0}\,z_0\epsilon .
$$

Each difference diagonal has norm at most the original norm by orthogonality, and the ratio of the two square-root weights is at most $\sqrt{1+J_0}$ there.

The bounded-below side remains bounded below by $3c_0/4$. Its adjoint, the onto side, has a bounded right inverse. More explicitly, let $F_0$ denote the original onto operator, either $T_+^\dagger$ or $T_-$. Its restriction to $(\ker F_0)^\perp$ is a bijection with inverse of norm at most $1/c_0$. Any change smaller than $c_0$ preserves this bijection by a Neumann series. Consequently the new kernel is a continuous graph over the old kernel; its dimension and Chern number persist. The perturbed physical operator on $\mathcal D(D)$ is closed: for a graph-convergent sequence write $w_j=D\psi_j$. On the complement of the scaled kernel the $w_j$ converge by the bounded inverse onto the closed range. Their kernel components then converge as well since $D^{-1}$ is injective with bounded inverse on the image of that finite-dimensional space. This connects the scaled statement to ordinary physical eigenvectors.

For the base model the surviving spectator amplitudes satisfy a geometric recurrence of ratio either $E$ or $\bar E$ past the head, and the stationary tag lies at the face. Zero extension of the active vector to the full cylinder gives a source confined to layers $0,-1$, bounded by $B\|u\|+g\|d\|$. The full-line inverse and its adjoint decay exponentially away from a source layer $z_0$: conjugate by $e^{\alpha\min(R,|z-z_0|)}$. Only two longitudinal hopping terms change, in norm by at most $2(e^\alpha-1)$ in total. Make this smaller than half the $0.73$ margin, use a Neumann series and take $R$ to infinity. These bounds are uniform in the transverse section, twists and energy.

For the perturbed model grade configurations by $q$, the largest depth of any excitation relative to the sea. The two-sided vacuum condition ensures that a nonzero process supported in a region sees an excitation there both before and after it acts. Hence the scaled onto operator $F$ has finite propagation $R_0$ in $q$, including when it is an adjoint. Writing $F_j$ for its difference diagonals, the formal conjugate $F(\alpha)=\sum_{|j|\le R_0}e^{\alpha j}F_j$ obeys

$$
\|F(\alpha)-F\|\le (2R_0+1)(e^{\alpha R_0}-1)\|F\| .
$$

Choose $\alpha>0$ so that this is below $c_0/8$. The graph argument again applies. The bounded identity $F e^{-\alpha q}=e^{-\alpha q}F(\alpha)$ shows that removing the weight maps $\ker F(\alpha)$ injectively onto $\ker F$, by their equal finite dimensions.

For uniform normalization let $P_0$ project onto $\ker F_0$. Every unit vector $w$ in $\ker F(\alpha)$ has $\|(1-P_0)w\|<3/8$. The base exponential estimate and $D\le4$ on its kernel allow a fixed cutoff $q\le R$, $D\le4$ retaining at least $3/4$ of the norm of every base kernel vector. Within this cutoff $w$ retains at least $(3/4)\sqrt{1-(3/8)^2}-3/8>0$. Removing the depth weight, and also $D$ for physical right kets, therefore gives norm bounded below by a fixed positive constant times $e^{-\alpha R}/4$. This proves a uniform exponential moment of the maximum excitation depth for normalized surviving states.

## 7. Absence of approximate bulk states in the disk

For each finite transverse section, put $T=(H-E)D^{-1}$, as in Section 5. Let $Z=T$ or $T^\dagger$, and let $P_Z$ be the orthogonal projection onto its kernel. The uniform lower bound on the excluded side also bounds the nonzero singular values on the other side. Thus $Z$ is bounded below by $c>0$ on the complement of its kernel. From the exponential bound in Section 6, if $\chi_R$ projects to configurations of maximum excitation depth at least $R$, then $\|P_Z\chi_R\|=\|\chi_RP_Z\|\le C e^{-aR}$. For a vector $v$ supported in that region,
$$
\|Zv\|\ge c\sqrt{1-C^2e^{-2aR}}\,\|v\|.
$$
The corresponding bound for $H-E$ follows by using $v=D\psi$, because $D$ commutes with $\chi_R$ and $D\ge I$. On the adjoint domain use $T^\dagger\psi=D^{-1}(H-E)^\dagger\psi$ and $\|D^{-1}\|\le1$. The estimates exclude both right and adjoint approximate eigenvectors escaping into the bulk, uniformly in transverse section.


## 8. Context

[Exceptional topological insulators](https://arxiv.org/abs/2008.01090) motivates the surface question. [Many-body topology of non-Hermitian systems](https://arxiv.org/abs/2202.02548) uses flux insertion to study the interacting one-dimensional winding. [Intrinsic non-Hermitian topological phases](https://arxiv.org/abs/2509.06879) treats the free classification and identifies interaction stability as a further question. The role of shift orientation and the distinction between half-space and finite boundaries are familiar from [Okuma et al.](https://arxiv.org/abs/1910.02878) and [Nakamura et al.](https://arxiv.org/abs/2205.15635). [Collective non-Hermitian skin effect](https://www.nature.com/articles/s42005-024-01564-2) studies interacting particle–hole excitations. In the present model a surface pair makes one of two otherwise remote bands resonant. This gives a switch between left and right Chern bundles with identical periodic strong winding and vanishing periodic weak windings.
