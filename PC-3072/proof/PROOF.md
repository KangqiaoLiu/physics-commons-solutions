# Single-lift decomposition in the PC-3072 AKLT algebras

The result below is for the [public statement](https://openrsi.foundation/openrsi-physics/#commons/p/PC-3072), including its exact normalized spin-one boundary vectors. The corresponding complete formal proof is in `../submission/Solution.lean`. No translation invariance of the Hamiltonian is assumed. If all summands have support in intervals of length at most \(r\), a sufficient, nonoptimal size bound is \(L\ge \max\{4,r,4(2r+1)(r+4)\}\). Replace \(r\) by range plus one when the convention uses diameter.

## 1. The algebra acts fully on the orthogonal complement

Write \(\mathcal T=\bigcap_j\ker\Pi_j\), including the edge projectors if present. The forbidden subspace on every triple contains \(\lvert--\alpha\rangle\) and \(\lvert\alpha--\rangle\) for all site labels \(\alpha\). The unraised open AKLT ground space has zero coefficients on them because a double minus is a spin-two bond, and the raising operator cannot generate a minus. The forbidden spaces at both ends also contain \(\lvert--\rangle\).

For any adjacent pair \(D\) put \(e_D=\lvert--\rangle\langle--\rvert_D\). By complex linear combinations of the Hermitian compressions, \(B\) contains all local matrix units on the forbidden spaces. Thus \(e_D\otimes X_k\) lies in \(B\) for every one-site matrix \(X_k\) on a site \(k\) adjacent to \(D\). Identities off the indicated support are implicit.

In fact \(B\) contains \(e_D\otimes\operatorname{End}(\mathcal H_{D^c})\). To extend the controlled matrix algebra from an interval \(I\supseteq D\) to the adjacent site \(k\), take the pair \(D'\subset I\) immediately next to \(k\). Choose any product vector \(f\) on \(I\setminus D\) with minus on \(D'\setminus D\). Sandwich \(e_{D'}\otimes X_k\) between \(e_D\otimes|u\rangle\langle f|\) and \(e_D\otimes|f\rangle\langle v|\). The resulting operator is \(e_D\otimes|u\rangle\langle v|\otimes X_k\). Induct in either direction, including around the ring. All adjacent pairs needed in this argument lie in a bulk triple.

Let \(\Omega=\lvert-\cdots-\rangle\). If \(v\) is any local forbidden vector and \(w\) an arbitrary vector on its complement, choose a product \(a\) in the same forbidden space with a double minus on a pair \(D\). The preceding controlled algebra gives \(|a,w\rangle\langle\Omega|\). Left multiplication by the compressed local matrix unit \(|v\rangle\langle a|\) gives \(|v,w\rangle\langle\Omega|\). Varying the local forbidden spaces, their global ranges span \(\mathcal T^\perp\). Taking products with adjoints now gives every matrix unit on \(\mathcal T^\perp\). Consequently
\[
 B=\operatorname{End}(\mathcal T^\perp)\oplus\mathbb C I_{\mathcal T}.
\]
The local allowed spaces are weight-graded, so \(S=S_{\rm tot}^z\) reduces \(\mathcal T\). Every \(H\in A\) therefore restricts to a polynomial in \(S|_{\mathcal T}\); write its scalar eigenvalue at each weight \(m\) as \(E(m)\). It suffices to show that \(E(m)=a+cm\) on the entire kernel. Then \(K=H-cS\) is Hermitian and extensive local, and the block formula gives \(K\in B\). This does not require the individual terms of a local expansion of \(K\) to be in \(B\).

In examining the weights we may replace \(H\) by its \(U(1)\) average: the restriction to \(\mathcal T\) is unchanged, and every individually averaged summand conserves the charge on its own support and keeps that support.

## 2. The literal open boundaries leave at most two weights

For a kernel vector, denote computational-basis coefficients by \(\Psi(\cdot)\), suppressing unchanged sites. The exact local certificate derives the following relations from the problem's spin-two ground space and its raised span. These are also among the relations in [Moudgalya–Motrunich, Appendix E](https://arxiv.org/html/2209.03377v3#A5):
\[
\begin{gathered}
\Psi(0-)=-\Psi(-0),\quad \Psi(++-)=\Psi(-++),\quad
\Psi(0+-)=\Psi(+-0),\quad \Psi(0++)=-\Psi(++0),\\
\Psi(+-)+\Psi(-+)+2\Psi(00)=0,\qquad
2\Psi(0+0)+\Psi(++-)-\Psi(+-+)=0.
\end{gathered}
\]
Every two-site relation holds at either position in a bulk triple.

The left boundary excludes \(-+\) and sets \(\Psi(+-)=-\Psi(00)\) there, so the two-site \(m=0\) relation forces both coefficients to be zero. The left boundary thus kills every coefficient containing minus at either of its two sites. Slide the first minus in any string toward the left: it can pass a preceding zero, a preceding plus pair, or the preceding zero in \(0+-\), by the first three relations. If it is past site 2, one of these cases always applies. All strings with a minus therefore vanish.

For a string with two or more zeros, bring two successive zeros to separation one or two by moving \(0\) over plus pairs. An adjacent \(00\) or substring \(0+0\) then forces its coefficient to vanish using the last two relations and the absence of minus. Thus only the all-plus word and one-zero words survive, of weights \(L,L-1\). These two weights alone suffice: every function on them is affine. More explicitly the one-zero amplitudes satisfy \(a_{j+2}=-a_j\), \(a_1=-a_2\), and \(a_{L-1}=-a_L\); this sector has dimension one at even \(L\), zero at odd \(L\), using the local allowed vectors \(+++\), \(+0+\), \(++0-0++\). No identification with a differently normalized open-chain AKLT tower is used. In particular the factor 2 in the bulk two-site relation cannot be dropped.

## 3. Periodic kernel: tower and extra states

Use \(E=|1\rangle\langle2|\), \(F=E^\top\), \(Z=\mathrm{diag}(1,-1)\) and the virtual AKLT matrices
\[
 A_+=\sqrt2 E,\qquad A_0=-Z,\qquad A_-=-\sqrt2 F.
\]
The trace MPS is \(G\); its open three-site virtual components span the four ground states, as can be checked by the spin-two bond bras. In \(\Psi(t)=e^{tQ}G\), the plus matrix at site \(j\) becomes \(\sqrt2(E-2(-1)^j tF)\); the other two matrices are unchanged. The coefficient \(\psi_n=Q^nG/n!\) has weight \(2n\), and belongs to \(\mathcal T\) by the local raised-span construction. The word \(+^{2n+1}-0^{L-2n-2}\) shows \(\psi_n\ne0\) for \(0\le n\le L/2-1\): at \(t=1/2\) the odd plus product has a nonzero upper-right entry and the remaining trace is nonzero because the minus is rank one. The all-plus coefficient is nonzero just for \(4\mid L\) (the explicit transfer product in section 5 gives this). The all-plus state itself lies in the kernel at either even length. At \(L=0\bmod4\) there are also the one-zero waves \(i^j\) and \((-i)^j\), both of weight \(L-1\), by the local high-weight vectors and the period-four condition.

These states exhaust the kernel by the **analytic upper bounds** of [Moudgalya–Motrunich, Appendix E.3](https://arxiv.org/html/2209.03377v3#A5.SS3): \(L/2+3\) at \(L=0\bmod4\), \(L/2+1\) at \(L=2\bmod4\). Their three-site construction in Eq. (86) is exactly the problem's. An independent derivation of these dimension bounds by cyclic word reduction is given in [PERIODIC_SOLUTION.md](PERIODIC_SOLUTION.md) and formalized in the accompanying Lean proof. The supplied local certificate verifies the equivalence of their amplitude constraints (98)–(107) with this construction. Their numerical observations of irreducibility or of lower bounds on kernel dimension are not used. The explicit vectors above attain the analytic upper bounds.

## 4. The tower eigenvalues are affine

Let \(\operatorname{ad}_Q(X)=[Q,X]\). Each on-site raising summand \(q_j\) has \(q_j^2=0\), so \(\operatorname{ad}_{q_j}^3=0\), and these site superoperators commute with one another. On an \(r\)-site term the multinomial expansion gives \(\operatorname{ad}_Q^{2r+1}=0\). This holds on the full sum. Acting on \(Q^nG\) gives a vanishing forward difference of order \(2r+1\) of \(E(2n)\) whenever \(Q^{n+2r+1}G\ne0\). An affine initial stretch of at least \(2r+1\) eigenvalues therefore forces affineness at every nonzero tower level.

To get the initial stretch, put \(M=2r+1\) and arrange \(2M\) blocks cyclically, each consisting of a minus marker followed by a segment of at least \(r+3\) sites. Alternate active and passive segments. Start each segment with \(+00\cdots0\); in each active one independently allow \(+++0\cdots0\) instead. Extra sites can be zeros in a passive segment. The word \(\sigma_\epsilon\) for bits \(\epsilon_1,\ldots,\epsilon_M\) then has weight \(2|\epsilon|\). Its amplitude in \(\Psi(1/2)\) is nonzero: the minus matrices are proportional to \(|2\rangle\langle1|\), so the trace factors into upper-right matrix entries for the segments. Both patterns have nonzero such entries.

For a single averaged local summand \(h\), consider
\[
 R_h(\epsilon)=\frac{\langle\sigma_\epsilon|h|\Psi(1/2)\rangle}
                    {\langle\sigma_\epsilon|\Psi(1/2)\rangle}.
\]
Expand the numerator on basis strings on the support of \(h\). A support of length at most \(r\) meets at most one marker. All unchanged markers factor each amplitude, also when a touched marker is removed by the local substitution. The only factors not canceled against the denominator are in one segment, or two neighboring segments if a marker is touched. Neighboring segments cannot both be active. The row of the matrix \(h\) also depends on at most that one active bit. Thus \(R_h\) depends on at most one bit (or is constant). This uses the unchanged markers bracketing the affected region and also holds across the ring seam.

Summing terms gives a function \(C+\sum_i b_i\epsilon_i\). But the sum is exactly \(E(2|\epsilon|)\) because the averaged terms conserve charge and the component of \(\Psi(1/2)\) in this weight is a tower eigenvector. One-bit tests give the same \(b_i\) for all \(i\); all \(M+1\) tested eigenvalues are affine. The finite-difference recurrence now proves the claim throughout the tower.

## 5. Extra periodic energies: exact separated-defect ratios

Place isolated zeros into the all-plus word, each farther than \(r\) from the coordinate seam and all pairs farther than \(r\) in the ring metric. With charge-conserving local terms, the local deficit seen by a term is zero or one; in the latter case a matrix element can only move that zero within the support, without crossing another defect or the seam.

After dividing every site tensor at \(t=1/2\) by \(\sqrt2\), put \(B_j=E-(-1)^jF\), \(P_j=B_1\cdots B_j\), \(P_0=I\). The zero insertion at \(j\) corresponds to \(D_j/\sqrt2\), where \(D_j=P_{j-1}(-Z)B_j^{-1}P_{j-1}^{-1}\). For a fixed number of zeros the common power of \(1/\sqrt2\) cancels, leaving amplitude proportional to \(\operatorname{tr}(D_{j_1}\cdots D_{j_k}P_L)\) for ordered defects. The four matrices \(D_j\) for \(j=1,2,3,4\) are respectively
\[
 \begin{pmatrix}0&-1\\1&0\end{pmatrix},\
 \begin{pmatrix}0&1\\1&0\end{pmatrix},\
 -\begin{pmatrix}0&-1\\1&0\end{pmatrix},\
 -\begin{pmatrix}0&1\\1&0\end{pmatrix}.
\]
They repeat, with \(D_{j+2}=-D_j\); \(P_L=I\) for \(L=0\bmod4\), \(-Z\) for \(L=2\bmod4\). The even-length product of defect matrices is diagonal with the ratio of its two entries \((-1)^{\#\mathrm{odd}}\), where the exponent counts odd-index defects. Therefore for an even number of zeros the trace is nonzero just when that count is even at \(L=0\bmod4\), odd at \(L=2\bmod4\). Moving an isolated zero from \(j\) to \(j'\) gives the ratio \(\cos(\pi(j'-j)/2)\): odd displacement switches parity and kills the trace; an even displacement only gives a sign.

Let \(e_F=E(L)\). For each interior \(j\) let \(\varepsilon_j\) be the sum over terms seeing \(j\) of their one-zero matrix row against the just-derived cosine ratios, minus their all-plus expectation. Since the terms seeing different isolated defects are disjoint as sets of terms, every nonzero \(k\)-zero test gives the exact identity
\[
 E(L-k)=e_F+\sum_{j\ \mathrm{defect}}\varepsilon_j .
\]
Here \(k\) is even and the nonzero tested coherent amplitude comes from the indicated tower sector. The row for a summand seeing no defect is just its all-plus expectation. No nonzero amplitude in the all-plus coherent tower coefficient is needed for defining \(e_F\).

**\(L=0\bmod4\).** The one-zero waves share eigenvalue \(E(L-1)\) since \(H\in A\) and the \(S\) weight is the same. Divide each wave's eigenvalue equation at site \(j\) by its own amplitude and average; its local ratios average to the same cosine. Thus \(\varepsilon_j=E(L-1)-e_F\). A well-separated same-parity two-zero test is nonzero and gives \(E(L-2)=2E(L-1)-e_F\). Since \(F\) is in the tower, the extra weight is at its affine midpoint.

**\(L=2\bmod4\).** A well-separated opposite-parity two-zero test is nonzero and gives \(\varepsilon_j+\varepsilon_k=E(L-2)-e_F\). Any two interior positions of the same parity have a common interior opposite-parity partner far from both at the stated large size. Thus \(\varepsilon=a\) on even interior sites and \(b\) on odd ones. Compare far-separated four-zero tests with three even/one odd and one even/three odd. Both are nonzero in the same tower sector, so \(3a+b=a+3b\). This gives \(a=b\), and \(E(L-4)-e_F=2(E(L-2)-e_F)\). Hence the extra all-plus weight \(L\) lies at the affine extrapolation from the top two nonzero tower weights.

The affine law now holds on the entire kernel for either boundary condition. Applying section 1 proves the required decomposition. \(\square\)

## Sources

- [Physics Commons PC-3072 public task](https://openrsi.foundation/openrsi-physics/#commons/p/PC-3072).
- S. Moudgalya and O. I. Motrunich, [Exhaustive Characterization of Quantum Many-Body Scars using Commutant Algebras](https://arxiv.org/html/2209.03377v3), §V.3, App. D.2, and the analytic periodic upper bound in App. E.3.
- N. O’Dea, L. Gioia, S. Moudgalya, and O. I. Motrunich, [Locality forces equal energy spacing of quantum many-body scar towers](https://arxiv.org/html/2601.14206), §V.4. This provides context and explicitly leaves the AKLT case open, rather than proving the result used here.

**Match to the formal range convention.** The gate uses one Hermitian length-\(r\) matrix per eligible start and a sum of embeddings. If \(L\ge r\), each single-site contribution to \(S\) can be assigned to a valid length-\(r\) interval containing that site, tensoring with identities on the other sites. At a fixed start combine contributions before embedding. Subtracting \(cS\) therefore preserves exactly the original locality range.
