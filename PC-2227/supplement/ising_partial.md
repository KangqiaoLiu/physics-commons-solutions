# Registered tilted-field Ising milestone: all shell estimates except the effective-dimension rate

**Partial analytic result, not checked in Lean.** In the registered periodic tilted-field Ising model, take \(h=-1\) and any fixed \(g>0\). The shell mass, exponential shell dimension, nonequilibrium separation, and an atypical-eigenvector fraction bound hold simultaneously for every sufficiently large integer chain length and for every complete energy eigenbasis in the momentum-zero sector. The missing premise of the registered result is a strong enough lower bound on \(D_{\mathrm{eff}}\) for these *same* fields. The separate two-orbital example in PROOF.md does not supply that bound.

## 1. Moments in the translation-invariant sector

Use the problem's Hamiltonian
\[
H=\sum_{j\bmod V}(Z_jZ_{j+1}+gX_j-Z_j),\qquad
M=\frac1V\sum_j Z_j .
\]
Let \(T\) be one-site cyclic translation and \(P_0=V^{-1}\sum_{r=0}^{V-1}T^r\). The two operators \(H,M\) preserve \(P_0\). The projector \(P\) onto the energy window \([-V^{2/3},V^{2/3}]\) in this sector commutes with \(H\), but we do not assume \([P,M]=0\). Write \(D=\operatorname{Tr}P\) and \(D_0=\operatorname{Tr}P_0\). Every \(T^r\) permutes the spin basis, so its trace is nonnegative and \(D_0\ge 2^V/V\). The Hermitian restriction has an orthonormal eigenbasis by finite-dimensional spectral theory.

For \(V\ge3\), Pauli orthogonality on the full space gives
\(\operatorname{Tr}(H^2)=2^V(2+g^2)V\).
For nontrivial \(T^r\) and a Pauli string \(B\),
\[
|\operatorname{Tr}(T^r B)|\le 2^{\gcd(V,r)}\le 2^{V/2}.
\]
Indeed \(B\) flips a fixed bit mask and multiplies a basis vector by a phase. A trace contribution requires that the configuration is sent to itself by a rotation with these prescribed flips. On each orbit of the rotation, choosing one bit determines all other bits; the orbit admits at most two solutions, and any phases have unit modulus. The sum of the absolute ordered-product coefficients of \(H^2\) is at most \((2+g)^2 V^2\). This gives the explicit sector bound
\[
\frac{\operatorname{Tr}(P_0H^2)}{D_0}
\le (2+g^2)V+(V-1)(2+g)^2 V^2 2^{-V/2}.
\]
Consequently \(D\ge (1-\epsilon_V) D_0\), where
\[
\epsilon_V=(2+g^2)V^{-1/3}+(V-1)(2+g)^2 V^{2/3} 2^{-V/2}.
\]
To see this use \(E^2>V^{4/3}\) outside the inclusive window. Since \(\epsilon_V=o(1)\), \(D\ge 2^V/(2V)\) eventually, hence \(D\ge e^{sV}\) for any fixed \(0<s<\log 2\), all sufficiently large \(V\).

## 2. Product-state weight and separation

At \(h=-1\) the diagonal part of \(H\) annihilates \(|\Omega\rangle\), all spins up. The \(V\) one-flip states are orthonormal, so \(\langle H\rangle_\Omega=0\) and \(\langle H^2\rangle_\Omega=g^2 V\). Since the initial state lies in the translation-invariant sector, the spectral Chebyshev bound gives \(W=\langle\Omega|P|\Omega\rangle\ge 1-g^2 V^{-1/3}>0\) eventually. The formulation uses inclusive endpoints, so this same inequality applies to the registered weight.

Let \(m_{\mathrm{mc}}=D^{-1}\operatorname{Tr}(PM)\). For either sign,
\[
e^{\pm\lambda V m_{\mathrm{mc}}}
\le \frac{\operatorname{Tr}(P e^{\pm\lambda V M})}{D}
\le \frac{2^V}{D}\cosh^V\lambda \quad(\lambda\ge0).
\]
The first step is Jensen, with the spectral measure of \(M\) in the normalized shell projector. The second is positivity and \(0\le P\le I\); it does not require commutation. The full trace factorizes because \(M\) is a sum of commuting \(Z_j\). Taking logs, using \(\log\cosh\lambda\le\lambda^2/2\), and minimizing shows
\[
|m_{\mathrm{mc}}|\le\sqrt{2\log(2^V/D)/V}=o(1).
\]
Thus \(|1-m_{\mathrm{mc}}|\ge1/2\) eventually, as required.

## 3. Atypical states in every energy basis

Fix any orthonormal energy eigenbasis of the momentum-zero sector. Within the shell, let \(A_B\) count its vectors with \(|\langle M\rangle-m_{\mathrm{mc}}|\ge1/4\). Such vectors satisfy \(|\langle M\rangle|\ge\delta_V:=1/4-|m_{\mathrm{mc}}|>0\) eventually. For the positive side, the inequality
\(\langle\phi|e^{\lambda V M}|\phi\rangle\ge\exp(\lambda V\langle M\rangle_\phi)\) lower-bounds each atypical vector's contribution to the full positive trace. The negative side uses \(-M\). Summing over the orthonormal vectors gives
\[
\frac{A_B}{D}\le 2\frac{2^V}{D}e^{-V I(\delta_V)},\qquad
I(\delta)=\tfrac12(1+\delta)\log(1+\delta)+\tfrac12(1-\delta)\log(1-\delta).
\]
Since \(\log(2^V/D)=O(\log V)\) and \(\delta_V\to1/4\), every fixed \(0<a<I(1/4)\) satisfies \(A_B/D\le e^{-aV}\) eventually, uniformly over the basis. This includes bases diagonalizing \(M\) compressed to degenerate energy subspaces. The argument establishes a certified exponent, not equality of the true atypical-state rate for Ising.

## 4. Why this does not prove the registered theorem

All estimates above hold for one common set of fields and one common sufficiently large volume cutoff, except the required lower bound \(D_{\mathrm{eff}}\ge D e^{-\eta V}\) with \(\eta<a\). In particular, shell concentration controls the sum of spectral probabilities, not the sum of their squares. Even the elementary Krylov-rank bound illustrates the distinction: \(H^k|\Omega\rangle\) is supported on Hamming weights at most \(k\), and at weight exactly \(k\) each amplitude is \(k! g^k\) (every operation must flip a different spin), for \(k=0,\ldots,V\). These vectors are linearly independent, so the *unprojected* preparation sees at least \(V+1\) distinct energies. That says neither that most of the shell energies have appreciable weight nor that their inverse participation ratio satisfies the registered exponent.

A successful continuation must directly control individual **energy projector** weights or their summed square for fixed fields and all large \(V\). An eigenbasis-only overlap bound without controlling degeneracies would not establish this. The official theorem was inspected, but there is no submission for it and no official checker verdict.

## 5. Joint energy and magnetization estimate at \(g=1\)

The energy condition strengthens the certified atypical-state rate. Set \(S=\sum_j Z_j=VM\). For sign \(\sigma\in\{+1,-1\}\), \(\lambda\ge0\) and real \(\mu\), every atypical vector on that side satisfies
\[
\langle \sigma\lambda S+\mu H\rangle_\phi
\ge \lambda V\delta_V-|\mu|V^{2/3}.
\]
Jensen applied to the spectral measure of the **single Hermitian operator** \(\sigma\lambda S+\mu H\) gives a lower bound on each vector's contribution to the trace of its exponential. In the other direction, applying Golden–Thompson to the diagonal and off-diagonal terms and tracing in the \(Z\) basis gives
\[
\operatorname{Tr}e^{\sigma\lambda S+\mu H}
\le \cosh(g\mu)^V\,\operatorname{Tr}(T_{\mu,\sigma\lambda-\mu}^{\,V}),\qquad
(T_{K,b})_{u,v}=e^{Kuv+b(u+v)/2},\quad u,v\in\{-1,+1\}.
\]
Here the diagonal entries of \(e^{g\mu\sum_j X_j}\) are all \(\cosh(g\mu)^V\). The eigenvalue of largest modulus of the positive-entry transfer matrix is
\(\rho(K,b)=e^K\cosh b+\sqrt{e^{2K}\sinh^2 b+e^{-2K}}\), so its power has trace at most \(2\rho(K,b)^V\), also when the smaller eigenvalue is negative. Thus the side-\(\sigma\) count divided by \(D\) is bounded by
\[
\frac{2^{V+1}}{D}\exp\left[-V R_\sigma
   +\lambda V|m_{\rm mc}|+|\mu|V^{2/3}\right],\qquad
R_\sigma=\frac{\lambda}{4}-\log\!\left[
  \cosh(g\mu)\frac{\rho(\mu,\sigma\lambda-\mu)}{2}\right].
\]
All the corrections to the exponent are \(o(V)\). For \(g=1\), take \((\lambda,\mu)=(0.31,0.10)\) on the positive side and \((0.525,-0.17)\) on the negative side. The exact rational interval certificates in `../verification/verify_ising_rates.py` give respectively \(R_+>0.0409\) and \(R_->0.0578\): they certify \(\cosh(\mu)\rho/2<e^{\lambda/4-r}\) by finite Taylor bounds and a rational upper bound for the square root. Therefore \(A_B/D\le e^{-0.0409 V}\) eventually, uniformly in the choice of energy basis, because the strict gaps absorb the \(o(V)\) terms and constants. The separate magnetization-only exponent is below \(0.03159\). These are bounds, not the exact rate for tilted-field Ising.

## 6. A polynomial participation bound and its limitation

There is an unconditional lower bound on the **actual** effective dimension, not just a count of nonzero overlaps. Apply Theorem 1 (product-state case) of [Cramer, Brandão, Guţă, Alhambra and Scandi, A Berry-Esseen Bound for Quantum Lattice Systems](https://arxiv.org/html/2605.03829v1) to the all-up state and the periodic nearest-neighbor Hamiltonian. Its conditions hold for any fixed \(g>0\): the ring has a uniform one-dimensional bound on the size of distance spheres under shortest-path distance, the interaction range and norms are uniformly bounded, the state is a sitewise product, and the variance is \(g^2 V\) by §2. Accordingly the energy cumulative distribution of \(H/(g\sqrt V)\) differs from the continuous standard normal cumulative distribution by at most \(K_g/\sqrt V\), uniformly in the energy argument. This full-space calculation measures the same energy on the initial state as the restriction to momentum zero, since the state is already in that sector.

A jump at any individual energy is at most \(2K_g/\sqrt V\), by comparing the value and left limit with the same Gaussian value. This bounds the weight of the whole degenerate energy eigenspace, not just an individual eigenvector. Conditioning on the shell divides by \(W\), so for its normalized weights \(p_E\),
\[
D_{\rm eff}^{-1}=\sum_E p_E^2\le\max_E p_E\le
  \frac{2K_g}{W\sqrt V},\qquad
D_{\rm eff}\ge \frac{W\sqrt V}{2K_g}.
\]
The shell weight tends to one; hence the registered Ising quench has \(D_{\rm eff}=\Omega(\sqrt V)\) for any fixed \(g>0\) at \(h=-1\). This does not imply the exponential rate in §4.

In fact energy statistics at the central-limit scale alone cannot settle that rate. For the comparison Hamiltonian \(g\sum_j X_j\), with the same initial state and a centered half-width-\(V^{2/3}\) shell, the entire energy weights are the binomial probabilities \(2^{-V}\binom Vk\). They are unchanged by restricting to the momentum-zero sector. The unconditioned sum of their squares is \(4^{-V}\binom{2V}{V}\) by Vandermonde. The shell removes exponentially small mass by the binomial tail bound, which changes the sum of squares by at most exponentially small terms before conditioning, so \(D_{\rm eff}\sim\sqrt{\pi V}\) after conditioning. Yet that momentum-zero shell still has dimension at least \(2^V/(2V)\) for large \(V\): the trace-moment argument in §1 applies with only \(gX\) terms. Also \(M\) has zero compression into each energy eigenspace because each \(Z_j\) flips one \(X\) eigenvalue; all energy eigenvectors have zero magnetization expectation. Thus even an especially strong rarity bound cannot replace control at the individual-energy scale. This is a comparison, not a counterexample to the fixed interacting Ising task.
