# PC-2227: strong-field bounds for the tilted-field Ising chain

## 1. Controlled magnetization and the effective-dimension condition

Take the official periodic spin chain \(H=\sum_j(Z_jZ_{j+1}+gX_j-Z_j)\), at fixed \(g=32\), and \(M=V^{-1}\sum_j Z_j\). For any full energy eigenspace with orthogonal projector \(P_E\), \(P_E[H,\sum_j Y_j]P_E=0\). Since \([X,Y]=2iZ\) and \([Z,Y]=-2iX\),
\[
g P_E M P_E =
V^{-1}P_E\sum_j(-X_j+X_jZ_{j+1}+Z_jX_{j+1})P_E .
\]
Each term before signs has norm one, so \(\|P_E M P_E\|\le3/g\). This also holds after restricting to momentum zero, and bounds the microcanonical mean by \(3/g\). Thus every shell eigenvector differs from the microcanonical mean by at most \(6/g<1/4\); this includes arbitrary choices inside degenerate blocks. The all-up initial mean is one and is separated from the microcanonical mean by more than \(1/2\). The previously proved statements \(W\to1\) and \(D=(1+o(1))2^V/V\) still apply because \(g\) is fixed.

The only remaining requirement at these parameters is equivalent to \(\liminf_{V\to\infty}V^{-1}\log D_{\rm eff}>0\) for the normalized shell state. Necessity follows from \(D_{\rm eff}\ge D e^{-\eta V}\ge e^{(s-\eta)V}\). Conversely, if \(D_{\rm eff}\ge e^{cV}\) eventually for \(0<c<\log 2\), take \(\eta=\log 2-c/2\), choose \(\eta<s<\log 2\), and take any \(a>\eta\), since the atypical count is zero. The bound \(D\le2^V\) then gives the desired comparison. Nothing here establishes that \(c\) exists.

A separate consequence is that the infinite-time average of \(M\) is within \(6/g\) of the shell microcanonical mean for any initial state in the sector, since the infinite-time dephasing preserves only blocks \(P_E M P_E\). It does not control instantaneous fluctuations.

## 2. An interacting comparison and the Dicke-subspace leakage

Replace the \(ZZ\) term with isotropic exchange \(\sum_j \boldsymbol\sigma_j\cdot\boldsymbol\sigma_{j+1}\). This comparison is not the official Hamiltonian. Each exchange equals \(2\,\mathrm{Swap}_{j,j+1}-I\), hence acts as the identity on the completely permutation-symmetric subspace. The all-up state stays there under exchange and the uniform field. Diagonalizing the one-site field shows that the all-up state's probabilities on its distinct energies are binomial with parameter \((1+1/\sqrt{1+g^2})/2\), mean energy zero and variance \(g^2V\). For fixed \(g>0\) the binomial maximum is \(O(V^{-1/2})\) and a window of \(O(\sqrt V)\) around the mean carries fixed positive mass. Together these give \(D_{\rm eff}=\Theta(\sqrt V)\), also after the centered \(V^{2/3}\)-width shell conditioning. The exchange commutes with \(\sum Y_j\), so the same commutator bound (now \(1/g\)) removes all atypical eigenvectors at \(g=32\). The full shell dimension in momentum zero remains exponential by the full-space second-moment and rotation-trace method used in ising_partial.md. Thus even genuine two-spin interactions and zero atypical count do not themselves imply exponential participation.

The specified \(ZZ\) Hamiltonian does not preserve this symmetric sector. Let \(D_n\) be the normalized symmetric Dicke state with \(n\) down spins and let \(K\) count oriented up-to-down domain starts in a uniformly drawn cyclic word with that fixed down count. \(Z_jZ_{j+1}\) summed over bonds has diagonal value \(V-4K\). The uniform field preserves the symmetric subspace, so \(\|(I-P_{\rm sym})HD_n\|^2=16\,\mathrm{Var}(K)\). Among the ordered pairs of distinct domain starts, only disjoint edges can both occur; there are \(V(V-3)\) such ordered pairs. Counting without replacement gives
\[
\mathbb E K=\frac{n(V-n)}{V-1},\qquad
\mathbb E[K(K-1)]=\frac{n(n-1)(V-n)(V-n-1)}{(V-1)(V-2)}.
\]
Consequently
\[
\|(I-P_{\rm sym})HD_n\|^2=
\frac{16 n(V-n)(n-1)(V-n-1)}{(V-1)^2(V-2)} .
\]
For \(V\ge5\), a symmetric energy eigenvector would have no amplitudes for \(2\le n\le V-2\): the leakage from each \(n\) lies in a different down-count sector. The \(n=2,V-2\) components of its within-symmetry eigenvalue equation then force the \(n=1,V-1\) amplitudes to vanish, since \(g>0\) and the transverse field connects neighboring Dicke states with nonzero coefficients. The \(n=1,V-1\) components then force \(n=0,V\) to vanish. This excludes the comparison's exact confinement mechanism, but does not control the distribution over the actual tilted-Ising eigenvalues.

## 3. Further estimates and finite-size diagnostics

- Earlier independent Sol audit of the public two-orbital construction found no mathematical error, including the fixed charge and parity, periodic seam, and narrow energy window. The model is locally equivalent to a free model and uses an extra exact charge; it cannot substitute for the official Ising case.
- Another Sol review strengthened the Ising shell concentration. For the all-up state, at \(h=-1\) the diagonal energy of a word is \(2n-4K\), of absolute value at most \(2n\). Conjugating \(-H\) by the product of all \(Z_j\) fixes the all-up state and makes the off-diagonal terms nonnegative. After a scalar shift to entrywise nonnegative matrices, monotonicity of nonnegative matrix powers bounds both signs of the energy moment-generating function by the product model \(2\sum_j n_j+g\sum_jX_j\). The one-site spectral law has zero mean and range length \(2\sqrt{1+g^2}\). Hoeffding gives \(W\ge1-2\exp[-V^{1/3}/(2(1+g^2))]\). This does not control how mass is split inside the shell.
- The Sol obstruction search found no counterexample. Its floating-point calculation for \(h=-1,g=1\), with 18 spins, reported \(W=0.904108\), \(D_{\rm eff}\approx1464.36\), and 4920 reflection-even momentum-zero energy eigenvectors in the shell. The all-up state has exactly zero weight in the reflection-odd subspace. The reported dimension is only the even count; it does not replace the prescribed full momentum-zero dimension. This diagnostic is a report from that run, not a raw log included here or a statement about the limit.
- Matching \(K\) real linear spectral statistics can be done with an alternative distribution supported on at most \(K+1\) actual shell energies, by Carathéodory. This is a limitation of using these statistics alone, not an alternate spectral measure for the required preparation. A positive triangular time filter of duration \(T\) also includes the central return peak: variance \(O(V)\) forces a peak of width \(\Omega(1/\sqrt V)\). Its filtered collision upper bound is therefore itself at least order \(1/(T\sqrt V)\) at fixed or growing \(T\). No exponential spectral-spreading conclusion follows from existing short-time estimates.

## Verification status

The new exact-arithmetic check enumerates cyclic words at sizes 4–14 and checks the domain-start identities and Dicke leakage rate. It also checks the rational thresholds in the strong-field reduction. The analytic arguments above are independent of that finite check. There is still no complete Lean solution or official checker run. The official restricted files are not included.
