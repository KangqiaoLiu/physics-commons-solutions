# PC-277. Fourier optimality and rigidity for arbitrary measurements on a maximally entangled pair

Consider two observers sharing $|\Phi_d\rangle=d^{-1/2}\sum_{\ell=0}^{d-1}|\ell,\ell\rangle$ with $d\ge3$. Alice and Bob each choose between two positive operator-valued measures (POVMs) on $\mathbb C^d$. Their effects $A_x(a)$ and $B_y(b)$ are positive semidefinite and sum to the identity for each setting $x,y\in\{0,1\}$, with outcome labels $a,b\in\{0,\ldots,d-1\}$. No rank restrictions are imposed. Write $[q]_d$ for the least nonnegative residue of $q$ modulo $d$. In the residue convention the Collins–Gisin–Linden–Massar–Popescu (CGLMP) score is
$$
 S_d=\mathbb E[A_0-B_0]_d+\mathbb E[B_0-A_1-1]_d
       +\mathbb E[A_1-B_1]_d+\mathbb E[B_1-A_0]_d .
$$
Each expectation uses the two indicated outcomes in their own setting pair, with probabilities $\operatorname{Tr}(A_x(a)^{\mathsf T}B_y(b))/d$. A smaller score gives a larger violation.

Let $F(\nu)$ be the projector onto the vector with entries $d^{-1/2}e^{2\pi i\ell\nu/d}$. The Fourier measurements $A_x^F(a)=F(a+x/2)$ and $B_y^F(b)=F(-b+1/4-y/2)$ minimize $S_d$:
$$
 S_d\ge S_F(d)=2(d-1)-\frac{2}{d}\sum_{k=1}^{d-1}(d-k)\sec\frac{\pi k}{2d}.
$$
Equality holds exactly when a single unitary $U$ gives
$$
 A_x(a)=U A_x^F(a) U^\dagger,\qquad
 B_y(b)=\overline U B_y^F(b)\overline U^\dagger
$$
for every setting and every label. Here $\overline U$ denotes entrywise complex conjugation in the Schmidt basis.

The reference strategy and its Bell value are described by [Collins et al., Phys. Rev. Lett. 88, 040404 (2002)](https://doi.org/10.1103/PhysRevLett.88.040404), [Eqs. (12)–(20)](https://arxiv.org/pdf/quant-ph/0106024). We use the projective theorem of [Turturean and Bao (TB)](https://github.com/physical-superintelligence/oqp-batch-2026/blob/7049357c42a8fe85262da08fdc10d57b4d9e67a0/oqp27-cglmp-inequalities/paper/oqp27-cglmp-inequalities.pdf). For general POVMs, we attach Fourier phases to the square roots of the effects. The resulting isometries preserve the observed correlations but their ranges can depend on the Fourier mode. Measuring the loss of overlap between these ranges gives a nonnegative contribution to the score gap. At equality the ranges coincide, which forces the original effects to be projections. This is the step that lets us use projective rigidity on the original state.

## 1. The score as a sum of overlaps

In the problem's notation add 1 modulo $d$ to each setting-1 outcome, for both parties. The four residues then have the equivalent convention
$A_0-B_0,B_0-A_1,A_1-B_1,B_1-A_0-1$
in the new labels. Denote the four lists of effects, in order, by
$E_{t,a}$ for $t=0,1,2,3$ corresponding to $A_0^T,B_0,A_1^T,B_1$; the transpose is in the Schmidt basis of $|\Phi_d\rangle$. With $\tau_d=\operatorname{Tr}/d$, each edge probability is $\tau_d(E_{t,a}E_{t+1,b})$, reading settings cyclically. Write $p(c)$ for the residue law averaged over the four edges, so $S_d=4\sum_c c\,p(c)$.

Let $\omega=e^{2\pi i/d}$, $\lambda_j=e^{\pi i j/(2d)}$ for $0\le j<d$, and define the isometries
$$
 D_{t,j}x=\sum_{a=0}^{d-1}|a\rangle\otimes\omega^{-ja}\sqrt{E_{t,a}}\,x,
 \qquad D_{4,j}=\omega^{-j}D_{0,j}.
$$
They preserve norms because each POVM sums to $I_d$. On the direct sum of four copies of $\mathbb C^{d}\otimes\mathbb C^d$ define
$$
 R_j=\sum_{t=0}^3 |t\rangle\langle t+1\bmod4|\otimes D_{t,j}D_{t+1,j}^\dagger,\qquad
 P_j=\bigoplus_{t=0}^3 D_{t,j}D_{t,j}^\dagger,\qquad V_j=\lambda_j^{-1}R_j .
$$
Then $R_j^\dagger R_j=R_j R_j^\dagger=P_j$, and multiplication around the four edges gives $R_j^4=\omega^j P_j$. Thus $V_j$ is normal, unitary of fourth power $I$ on its support $P_j$, and zero elsewhere. Each $P_j$ has rank $r=4d$ in ambient dimension $D=4d^2$.

Put $z_{jk}=\mathrm{Tr}(V_j^\dagger V_k)/r$. The normalization is by the support rank, so $z_{jj}=1$. Taking the trace over each edge and using
$D_{t,k}^\dagger D_{t,j}=\sum_a\omega^{(k-j)a}E_{t,a}$
gives
$$
 \frac{\mathrm{Tr}(R_k^\dagger R_j)}{r}=\sum_c p(c)\omega^{(k-j)c}.
$$
In particular the last edge contributes the phase $\omega^{j-k}$ for the shift by $-1$. Inversion with $d$ pairs per frequency gives
$$
 p(c)=d^{-2}\sum_{j,k}\omega^{(j-k)c}\lambda_j\overline{\lambda_k} z_{kj}.
$$
For a real list $c_1,\ldots,c_{d-1}$ let
$$
 L_c=\sum_{j<k}\left[c_{k-j}(1-\Re z_{jk})+c_{d-k+j}\Im z_{jk}\right],\qquad
 G_d=L_\beta,\quad \beta_k=\frac{1}{2d^2}\sec\frac{\pi k}{2d}.
$$
Summing the residues uses $\sum_{a=0}^{d-1}a\omega^{la}=-d/(1-\omega^l)$ at $0<l<d$ and
$e^{\pi i l/(2d)}/(1-\omega^l)=(\sec(\pi l/(2d))+i\csc(\pi l/(2d)))/4$.
Hence, identically,
$$
 S_d-S_F(d)=4d\,G_d . \tag{1}
$$
To check the reference value directly, the four lists of Fourier effects in the cyclic convention are $F(-a+t/4)$. Put $\eta=e^{\pi i/(2d)}$ and let $S$ be the backward cyclic shift $S|\ell\rangle=|\ell-1\bmod d\rangle$. If $J_j$ is diagonal with final $j$ entries $i$ and all other entries $1$, direct Fourier summation gives
$$
 M_t=\sum_a\omega^{-a} F(-a+t/4)=\eta^{-t}J_1^t S,
 \qquad M_t^j=\eta^{-tj}J_j^t S^j.
$$
For these projectors $D_{t,j}=D_{t,0} M_t^j$. Compress $V_j$ to the common range using $\bigoplus_t D_{t,0}$. Each of the first three edge blocks becomes $\eta^{-j}M_t^j M_{t+1}^{-j}=J_j^\dagger$ and the last is $\eta^{3j}M_3^j M_0^{-j}=J_j^3=J_j^\dagger$. Consequently $z_{jk}=1-(1+i)(k-j)/d$ for $j<k$. In $G_d$ the contribution at separation $h$ is $h(d-h)(\beta_h-\beta_{d-h})/d$, which changes sign under $h\mapsto d-h$. This proves that $S_F(d)$ in (1) is the actual reference score.

## 2. Pinching on a strip with a zero eigenspace

Here $\tau=\mathrm{Tr}/D$. We give the detail that permits partial supports. For Hermitian $B,Y$ in dimension $D$, write $C=\sum_b Q_bYQ_b$, where $Q_b$ are the distinct spectral projections of $B$. There is a positive finite measure supported on the product of the spectral intervals of $B,Y$ such that
$$
 \tau f(sB+tY)-\tau f(sB+tC)
 =t^2\int f''(sx+ty)\,d\nu(x,y) \tag{2}
$$
for every polynomial $f$ and complex $s,t$. This is the version of TB Lemma 8 needed when $B$ has three spectral values. We derive it from TB Lemma 7 (the trace-density moment identity based on [Heinävaara, Eq. (16)](https://arxiv.org/abs/2602.10373)).

For $x\notin\operatorname{spec}B$ use $H=B-xI$ itself in that lemma. Define
$$
 d\nu(x,y)=\frac{dx\,dy}{2\pi D}\sum_{\lambda\in\operatorname{spec}[(B-xI)^{-1}(Y-yI)]}|\Im\lambda|,
$$
counting multiplicities and assigning zero density on the exceptional vertical lines. A definite factor makes the product similar up to sign to a Hermitian matrix, proving the support claim. By TB Eq. (A2), for every integer $m\ge2$ the $y^{m-2}$ moment of the density at fixed $x$ is
$$
 \frac{1}{m-1}[u^m]\,\tau(B+uY-xI)_+^{m-1}.
$$
We may subtract the corresponding expression with $C$ because $[B,C]=0$ and each summand for $C$ is locally a polynomial of degree at most $m-1$ in real $u$ at fixed such $x$.

For $s>0$ multiply by $e^{sx}$ and integrate in $x$. We justify passing the coefficient through this integral in the difference. For a spectral cluster at $b$, the eigenvalues of $B+uY$ and $B+uC$ can be paired within $O(u^2)$. Indeed set $K_{ab}=-Q_aYQ_b/(a-b)$ between distinct eigenspaces and put the diagonal blocks of $K$ equal to zero. Then $K$ is skew-Hermitian and $e^{-uK}(B+uY)e^{uK}=B+uC+O(u^2)$; apply the ordered eigenvalue perturbation bound. Within this cluster replace $(\lambda-x)_+^{m-1}$ by $\mathbf 1_{x<b}(\lambda-x)^{m-1}$. The replacement affects only $|x-b|=O(|u|)$. On that interval the discrepancy, as a function of $\lambda$ near $b$, has Lipschitz constant $O(|u|^{m-2})$, also for $m=2$. Its integrals for the paired eigenvalues therefore differ by $O(|u|^{m+1})$. For the replaced expression the integrated cluster trace is analytic in $u$: its cluster spectral projection is a contour integral with a fixed gap to the other clusters, and the polynomial coefficients in $x$ are integrable with $e^{sx}$ on $x<b$. Thus the claimed exchange holds with no missed boundary contribution. In particular the pointwise coefficient is integrable.

The scalar identity $\int e^{sx}(\lambda-x)_+^{m-1}\,dx=(m-1)!s^{-m}e^{s\lambda}$ now yields
$$
 \int e^{sx}y^{m-2}d\nu=(m-2)!\,[t^m]\tau\left(e^{sB+tY}-e^{sB+tC}\right).
$$
For $m=2$ this proves finiteness of the positive measure since $x$ lies in a compact interval. The constant and linear coefficients of the exponential difference vanish by pinching. Summing the series proves (2) for the exponential, first for $s>0$, then by analytic continuation for all $s$. Scaling both arguments and equating powers proves (2) for polynomials.

If $\|B\|\le1$, $s=\rho<1$ with $0\le\rho$, $t=i$, (2) holds for holomorphic $f$ on $|\Re z|<1$: approximate uniformly by polynomials on a slightly larger closed rectangle than $|\Re z|\le\rho, |\Im z|\le\|Y\|$, still inside the strip; Cauchy's formula gives convergence of the second derivatives on the smaller rectangle. The two spectra are there by the numerical range bound.

Use the scalar strip function of TB Appendix A with
$$
 h(0)=h_0=\frac{8\,\mathrm{Catalan}}{\pi^2},\quad h'(0)=0,\quad h''(z)=-\sec(\pi z/2).
$$
Its real part $u(x,y)=\Re h(x+iy)$ extends continuously to the closed strip with $u(\pm1,y)=|y|$, $0\le u(x,y)\le h_0+|y|$ (TB Eq. (A9)), and $u(0,y)\ge h_0$ by $u_{yy}(0,y)=\operatorname{sech}(\pi y/2)$. Write $\mathcal U(X)$ for the average of $u$ over the eigenvalues of $X$ with multiplicity. Since $\Re\sec(\pi z/2)\ge0$, (2) implies
$\mathcal U(\rho B+iY)\ge\mathcal U(\rho B+iC)$.
Passing to $\rho\uparrow1$ needs only continuity of these finite spectral sums.

Suppose now $A,B$ are commuting Hermitian matrices with $A^2=B^2=P$ an orthogonal projection. On the support of $P$, the pinched spectral sum gives $\tau(P|C|)$; on its complement it contributes at least $h_0\tau(I-P)$. Since $A$ is zero off $P$ and $\tau(AY)=\tau(AC)$, we have proved
$$
 \mathcal U(B+iY)\ \ge\ \tau(AY)+h_0\tau(I-P). \tag{3}
$$
The second term is precisely the correction needed for normalization by support rank.

## 3. The analytic bound in support-rank normalization

Take any measurable $U(z)$ on the unit circle with values normal partial isometries of rank $r$, satisfying $U(z)^4=z^{-1}P(z)$ on their support $P(z)=U(z)^\dagger U(z)$. Use Haar probability on the circle and the normalized Hilbert–Schmidt norm $\|U\|_2^2=\int\tau(U^\dagger U)$. Put $W(s)=sU(s^4)$ for $|s|=1$. Then $W$ has eigenvalues in $\{0,\pm1,\pm i\}$ and $W(is)=iW(s)$. Thus $A=\Re W+\Im W$, $B=\Re W-\Im W$ are commuting mean-zero Hermitian matrices with $A^2=B^2=P(s^4)$. With $\mathcal H$ the circular Hilbert transform (multiplier $-i\,\mathrm{sgn}\,k$), Parseval gives
$$
 \int\tau(A\mathcal H B)=r/D-2\|\mathcal P_- U\|_2^2 .
$$
Indeed each Fourier mode $k$ of $U$ produces mode $4k+1$ of $W$ with positive sign for $k\ge0$ and negative sign for $k<0$, and the frequencies of $W^\dagger$ are disjoint from those of $W$; the pair of opposite frequencies contributes the signed squared norm. Here $\mathcal P_-$ retains the strictly negative frequencies.

The analytic matrix with boundary values $B+i\mathcal HB$ has value zero at the center. Its real part on each interior circle is the Poisson average of $B$ with norm strictly less than 1, by zero mean and positivity of the Poisson kernel. Thus the harmonic mean of the real part of its normalized holomorphic trace under $h$ is $h_0$. At the boundary this gives $\int\mathcal U(B+i\mathcal H B)=h_0$: radial limits hold almost everywhere and the scalar growth bound in Section 2 gives uniform integrability via the $L^2$ bound on the radial Hilbert transforms (one may bound the average absolute imaginary part of the eigenvalues by the Hilbert–Schmidt norm of the imaginary part using Schur triangularization). Applying (3) with $Y=\mathcal HB$ and averaging therefore shows
$$
 \frac{D}{r}\|\mathcal P_- U\|_2^2\ \ge\ (1-h_0)/2=\nu_4 . \tag{4}
$$
The correction in (3) gives the support-rank normalization in this extension of TB Lemma 2.

## 4. From the circle to the discrete inequality

We specify exactly where the scalar partition results of TB enter. Let $\sigma(x)=\sec(\pi x/2)$ for $0\le x<1$, and
$$
 (\mathcal B_d f)(k)=d\int_0^1 f(x){d\choose k}x^k(1-x)^{d-k} dx,
 \quad b(x)=-\tfrac12[x(1-x)\sigma(x)-2x/\pi]'',
$$
$$
 e_k=\sigma(k/d)-(\mathcal B_d\sigma)(k)-d^{-1}(\mathcal B_d b)(k),\quad 1\le k<d .
$$
Fix a partition into $d$ consecutive arcs, take $V(t)=V_j$ on arc $j$ and set $U(e^{2\pi it})=e^{-\pi it/2}V(t)^\dagger$. Then (4) applies. Its left side minus $\nu_4$ is nonnegative for every partition, including label rotations using $V_{j+d}=-iV_j$ for wrapping. In the expansion by the Abel-regularized negative-frequency kernel, all factors are the normalized pair traces $z_{jk}$, including $z_{jj}=1$. Consequently the coefficient formulas in TB Lemma 3, Eqs. (21)–(22), are unchanged. More explicitly, the constant same-arc terms cancel against the scalar reference $V_j=1$, whose negative-frequency norm squared is $\nu_4$ by TB Eq. (18); each cross-arc term is linear in $1-\Re z_{jk}$ and $\Im z_{jk}$. Averaging over cyclic assignments, the coefficient in $L_c$ is $(2d)^{-1}\int_0^1\sigma(x)\Pr(N_x=k)\,dx$, where $N_x$ counts partition boundaries in a length-$x$ arc from a uniform origin. The twist when a label wraps interchanges the complementary coefficients as in TB Eq. (22). Linearity of the trace and $z_{jj}=1$ suffice for this calculation.

For precision, TB Lemma 4, Eqs. (24)–(30), supplies a positive density for the $d$ boundary points for which the count probabilities are
$P_{d,k}(x)+v(x)P''_{d,k}(x)/d$,
where $P_{d,k}(x)={d\choose k}x^k(1-x)^{d-k}$ and
$$
 v(x)=-\tfrac12 x(1-x)+\frac{2x-1}{\pi[\sec(\pi x/2)-\csc(\pi x/2)]}.
$$
Singularities are filled by continuity. The scalar identity $(v\sigma)''=b-S$, with
$S(x)=(1-w\cot w)/\sin^2w$, $w=\pi(x-1/2)/2$, gives $S(x)=S(1-x)\ge1/3$. Integrating by parts as in TB Eq. (26), the nonnegative averaged form just obtained equals
$G_d-L_{e+s}/(2d^2)$,
where $s_k=d^{-1}(\mathcal B_d S)(k)$. In particular
$$
 G_d\ge L_{e+s}/(2d^2),\qquad s_k=s_{d-k}\ge\frac{1}{3(d+1)} . \tag{5}
$$
For the family in Section 1, the support-rank bound (4) and $z_{jj}=1$ give precisely the two normalizations required by this averaging argument.

## 5. Circulation bound for varying supports

Consider three normal partial isometries $V_i,V_j,V_k$, each of rank $r$ in the same space, unitary with fourth power one on its support $P_h$. Write $K_h=I-P_h$ and $F_{h,a}$ for the spectral projector at $\mathrm i^a$ ($a$ modulo four). Thus $V_h=\sum_a\mathrm i^aF_{h,a}$. Use the ordinary trace and Hilbert–Schmidt norm, displaying the factor $1/r$ explicitly. Set
$$
z_{uv}=\operatorname{Tr}(V_u^*V_v)/r,\quad
m_{uv}=1-\operatorname{Tr}(P_uP_v)/r,\quad
p_{uv}=(1-\Re z_{uv}+\Im z_{uv})/2.
$$
For an oriented edge $u<v$ define $h_{uv}(l)=\sum_a\|F_{u,a}F_{v,a+l}\|_{\rm HS}^2/r$ for $l=1,2$. Joint projector weights are nonnegative, add to $1-m_{uv}$, and each phase difference $l=0,1,2,3$ is weighted by $(1-\cos(\pi l/2)+\sin(\pi l/2))/2=0,1,1,0$, respectively. Hence
$$
p_{uv}=h_{uv}(1)+h_{uv}(2)+m_{uv}/2 .
$$
For a triangle $i<j<k$, put $H=\sum h_{uv}(1)$, $O=\sum h_{uv}(2)$ and $M=\sum m_{uv}$, summing over $ij,jk,ik$. We claim
$$
|\Im(z_{ij}+z_{jk}-z_{ik})|
   \le 4(H+O)+2M=4(p_{ij}+p_{jk}+p_{ik}). \tag{6}
$$

To prove this, insert the complete spectral decompositions at all three vertices, including each kernel. For labels $\alpha,\beta,\gamma$ in $\{1,\mathrm i,-1,-\mathrm i,0\}$, the joint coefficient of the real triple trace is $\Im(\bar\alpha\beta+\bar\beta\gamma-\bar\alpha\gamma)$. This is exact: insert the missing identity between or around the two projectors of each pair and take the real part of its trace, which is real before insertion. Terms with at least two zero labels vanish. For the first kernel term, taking the real part of the three-projector trace gives the exact expression
$$
\frac{1}{2r}\Im\operatorname{Tr}\bigl[K_i(V_j^*V_k+V_kV_j^*)\bigr].
$$
In fact, the trace of $K_iF_{j,b}F_{k,c}$ and the trace with the last two factors swapped are complex conjugates. With $\beta=i^b$ and $\gamma=i^c$, multiplying their half-sum by $\Im(\overline\beta\gamma)$ and summing proves the displayed identity. The two traces before taking the half-sum each have magnitude at most $r\sqrt{m_{ij}m_{ik}}$. Their Hilbert–Schmidt pairings are respectively $\langle V_jK_i,V_kK_i\rangle_{\rm HS}$ and $\langle V_k^*K_i,V_j^*K_i\rangle_{\rm HS}$; both use $V_h^*V_h=V_hV_h^*=P_h$. Cyclically putting $K_j$ or $K_k$ first gives the middle term with a minus sign and the last term with a plus sign. Their bounds are $\sqrt{m_{ij}m_{jk}}$ and $\sqrt{m_{ik}m_{jk}}$, respectively. Summing these three geometric means gives at most $M$.

For all three labels nonzero, define
$$
w_{bc}=\sum_a \Re\operatorname{Tr}(F_{i,a} F_{j,a+b} F_{k,a+c})/r .
$$
In these sums $a,b,c$ are exponents modulo four. The notation $w_{\varnothing c}$ replaces the middle factor by $K_j$. Half the all-nonzero contribution is
$$
w_{12}+w_{13}-w_{21}+w_{23}-w_{31}-w_{32},
$$
since its doubled coefficients are $\sin(\pi b/2)+\sin(\pi(c-b)/2)-\sin(\pi c/2)$. Resolve the identity at the middle vertex to obtain
$$
-w_{32}=-h_{ik}(2)+w_{02}+w_{12}+w_{22}+w_{\varnothing2}.
$$
Consequently the half-sum becomes
$$
-h_{ik}(2)+w_{02}+w_{22}
+2w_{12}+w_{13}-w_{21}+w_{23}-w_{31}
+w_{\varnothing2}. \tag{7}
$$

For three orthogonal projections (each Hermitian and idempotent) the absolute triple trace is bounded by the product of the Hilbert–Schmidt norms of any two adjacent pair products: for instance $\operatorname{Tr}(XYZ)=\langle YX,YZ\rangle_{\rm HS}$. Applying this and Cauchy–Schwarz in $a$ gives the following explicit bounds. Write $(A,B,C)$ for the square roots of $h_{ij}(1),h_{jk}(1),h_{ik}(1)$ and $(U,V,Z)$ for the analogous quantities at 2. Then
$$
\begin{aligned}
 |w_{02}|&\le ZV, & |w_{22}|&\le UZ,\\
 2|w_{12}|&\le ZA+ZB, & |w_{13}|&\le AV,\\
 |w_{21}|&\le UC, & |w_{23}|&\le UB, & |w_{31}|&\le VC,\\
 |w_{\varnothing2}|&\le\sqrt{m_{ij}m_{jk}} .
\end{aligned}
$$
In particular $ZA+ZB+AV+UC+UB+VC\le2\sqrt{HO}$, since each of $A,B,C$ and $U,V,Z$ appears twice. Also $Z^2+Z(U+V)\le(3/2)O$, since $Z(U+V)\le Z^2/2+(U+V)^2/2\le Z^2/2+U^2+V^2$. Doubling (7) and including the one-zero terms yields
$$
|\Im(z_{ij}+z_{jk}-z_{ik})|
 \le 3O+4\sqrt{HO}+2\sqrt{m_{ij}m_{jk}}+M
 \le 4(H+O)+2M ,
$$
because $4\sqrt{HO}\le4H+O$. This proves (6) on the varying supports.

## 6. A strict bound on the discrete term

As in TB Eq. (32), set $t_h=e_{d-h}-e_h$, extend $t$ periodically with $t_0=0$, and note the skew matrix $t_{v-u}$ has zero row sums. For edge $u<v$, summing $t_{v-u}+t_{w-v}+t_{u-w}$ over all $w$ gives $d t_{v-u}$, and the summands at $w=u,v$ vanish. Each triangle reverses sign in both factors under odd reordering. Thus
$$
 L_e=2\sum_{j<k} e_{k-j}p_{jk}
 +d^{-1}\sum_{i<j<k}(t_{j-i}+t_{k-j}-t_{k-i})\Im(z_{ij}+z_{jk}-z_{ik}).
$$
Put $q_h=(d+1)e_h$ and suppose that
$$
 q_h\ge L,\qquad |q_{d-h}-q_h|\le T
 \qquad(1\le h<d).
$$
Each edge belongs to $d-2$ triangles and the absolute value of each triangle coefficient before division by $d$ is at most $3T/(d+1)$. Combining (5), (6), and the symmetry of $s_h$ yields
$$
 L_{e+s}\ge\frac{2}{d+1}
 \left[L+\frac13-6\left(1-\frac2d\right)T\right]\sum_{j<k}p_{jk}.
$$
We verify
$$
 L+\frac13-6\left(1-\frac2d\right)T\ge\frac{d+1}{32d}.
 \tag{8}
$$
This is the scalar comparison used in the Lean proof. The two bounds on $q_h$ can be obtained by exact rational arithmetic as follows.

For $\theta=1/d$ and $y=1-h/d$, define
$$
 Q_k=\prod_{a=1}^k\frac{y+a\theta}{1+(a+1)\theta},\quad Q_0=1,\qquad
 E_k=\frac{(1+\theta)y^k-Q_k}{\theta}
  -\frac{(k+1)(k+2)}2 Q_k+\frac{k(k+1)}2Q_{k-1}\quad(k\ge1).
$$
The beta integrals for $e_h$ and the cosecant expansion in TB Appendix C, Eq. (C1), give
$$
 |q_h-f(\theta,y)|\le\varepsilon,\qquad
 f(\theta,y)=10^{-12}\sum_{a=1}^{10}c_a E_{2a-1},
 \qquad \varepsilon=\frac9{40000},
$$
where the ten scaled coefficients $10^{-12}c_a$ are the rational approximations used in this proof, with
$$
\begin{aligned}
(c_1,\ldots,c_5)&=(261799387799,75362478042,19606915981,4954856459,1242203718),\\
(c_6,\ldots,c_{10})&=(310774174,77707647,19427797,4857004,1214254).
\end{aligned}
$$
In particular, the rounding and omitted-series cost is bounded by
$1550\cdot10^{-12}+\sum_{a=11}^\infty (4/3)4^{-a}(1+4a^2)<\varepsilon$.
The corresponding identities and error estimates in the Lean source are
`scalarInfinite_reciprocal_eq_integralError` and `scalar_truncation_error_lt`.

For $3\le d\le32$, the following table gives lower bounds $l$ on $f(\theta,y)$ and upper bounds $u$ on $|f(\theta,1-y)-f(\theta,y)|$.
$$
\begin{array}{c|rr}
d & 1000l &1000u\\ \hline
3\text{--}12 &-29&49\\
13\text{--}20 &-14&46\\
21\text{--}32 &-10&39
\end{array}
$$
To reproduce the finite check, evaluate the displayed products and sums in rational arithmetic for each $d$ in its row and each integer $1\le h<d$. Compare the two quantities with $l$ and $u$ by clearing positive denominators. The Lean declarations `finite_single_3` through `finite_single_32` check all 495 pairs by kernel reduction. Substituting $L=l-\varepsilon$ and $T=u+2\varepsilon$ in (8) reduces it to an affine inequality in $d$ after multiplication by $d$; checking the endpoints of each row suffices.

For $d\ge33$, put $D_*(\theta)=\prod_{a=2}^{20}(1+a\theta)$ and $N(\theta,y)=10^{12}D_*(\theta)f(\theta,y)$. These are polynomials of degree at most 19 in each variable. In $N$, division by $\theta$ cancels because $Q_k(0,y)=y^k$. To check the estimate on the whole rectangle, set $x=33\theta$. Write $N_{pq}$ and $D_p$ for the monomial coefficients of $N(\theta,y)$ and $D_*(\theta)$, respectively. Define
$$
 b_{ip}=\binom{i}{p}/\binom{19}{p},\qquad
 n_{ij}=\sum_{p,q=0}^{19}N_{pq}33^{-p}b_{ip}b_{jq},\qquad
 u_i=\sum_{p=0}^{19}D_p33^{-p}b_{ip}.
$$
The 400 rational comparisons
$$
 |n_{ij}-11\cdot10^{9}u_i|\le 2\cdot10^{10}u_i,\qquad 0\le i,j\le19
$$
follow by expanding the preceding finite products and clearing denominators. The source checks both polynomial identities by expansion and all comparisons in `bernRow0` through `bernRow19`. The binomial theorem gives $x^p=\sum_i b_{ip}\binom{19}{i}x^i(1-x)^{19-i}$. Thus these are the Bernstein coefficients for $N(x/33,y)$ and $D_*(x/33)$. The nonnegative basis functions sum to one in each variable, so the centered estimate $|f-11/1000|\le1/50$ holds throughout $0<\theta\le1/33$, $0\le y\le1$. In particular $|q_h-11/1000|\le1/50+\varepsilon<1/48$. The positive center preserves the lower bound $q_h\ge-1/48$ and cancels in $q_{d-h}-q_h$, giving $|q_{d-h}-q_h|\le1/24$. With $L=-1/48$ and $T=1/24$, the left side of (8) minus its right side is $1/32+15/(32d)>0$.

Thus $L_{e+s}\ge (16d)^{-1}\sum_{j<k}p_{jk}$, and (1) and (5) imply $S_d\ge S_F(d)$.

## 7. Recovering the physical measurements at equality

If $S_d=S_F(d)$, all the nonnegative $p_{jk}$ vanish. In particular $m_{01}=0$, so $\|P_0-P_1\|_{\rm HS}^2=2r m_{01}=0$. In setting $t$, the block in row $a$, column $b$ of $D_{t,j}D_{t,j}^\dagger$ is
$$
 \omega^{j(b-a)}\sqrt{E_{t,a}}\sqrt{E_{t,b}}.
$$
For $a\ne b$, the factors at $j=0$ and $1$ differ, so $\sqrt{E_{t,a}}\sqrt{E_{t,b}}=0$. Multiplication by the two remaining square roots gives $E_{t,a} E_{t,b}=0$. Summing over $b$ now gives $E_{t,a}^2=E_{t,a}$. Thus the four original POVMs are projective.

Apply the projective rigidity theorem of TB to these projectors. In the cyclic convention it gives a common unitary $W$ with
$$
 E_{t,a}=W F(-a+t/4)W^\dagger.
$$
Here the multiplicity of the Fourier representation is one because the original dimension is $d$. For the two settings with shifted outcomes, $E_{2,a+1}$ has frequency $-a-1/2$ and $E_{3,b+1}$ has frequency $-b-1/4$ modulo $d$. Since $F(\nu)^{\mathsf T}=F(-\nu)$, restoring Alice's transpose gives precisely $U=\overline W$ for Alice and $\overline U=W$ for Bob, with the original labels. Conversely, $U\otimes\overline U$ preserves $|\Phi_d\rangle$ and hence every joint probability, proving the equality characterization.

The [physical-superintelligence source](https://github.com/physical-superintelligence/oqp-batch-2026/tree/e5dd29ca987a15c883f3a19a97372acf155b617c/oqp27-cglmp-inequalities/lean) provides the formal projective results and the analytic and scalar ingredients attributed above. The Lean proof adapts those ingredients to the support-dependent operators constructed from the original POVMs and applies projective standardization after equality has forced projectivity.
