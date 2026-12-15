# PC-385: Exact symmetric error exponent of adaptive quantum illumination

## Statement

Write \(B=N_B>0\), \(N>0\), \(0<\eta<1\). The null channel \(\mathcal R\) replaces a mode by the thermal state \(\tau_B\) of mean photon number \(B\). The other channel \(\mathcal L\) is the attenuator of transmissivity \(\eta\) with an independent thermal environment of mean \(B/(1-\eta)\) at each use. Both channels act identically on vacuum. At use \(k\) the input mode must have mean photon number at most \(N\) under each hypothesis after averaging the outcomes to date. No conditional per-record bound is imposed. All logarithms are natural.

Let
\[
 q(t)=\frac{\eta Nt}{(B+t)(N+1-t)},\qquad
 F(N)=\eta N\log(1+1/B)-\int_0^1\log(1-q(t))\,dt.
\]
With equal priors, we prove
\[
 \lim_{n\to\infty}-\frac1n\log\inf_{\text{allowed adaptive protocols}}P_e=F(N).
 \tag{1}
\]
For the corresponding infimum over parallel strategies,
\[
 \limsup_{n\to\infty}-\frac1n\log\inf_{\text{allowed parallel protocols}}P_e
 \le -N\log\left(1-\frac{\eta}{B+1}\right)<F(N).
 \tag{2}
\]
Equation (2) is a strict separation, not a formula for the exact parallel exponent. The mechanism is to confirm a tentative decision using a fresh block and a Stein test oriented towards that tentative hypothesis. A rejection leaves the record inconclusive. This event is rare under each hypothesis, permitting a final high-energy input on that event without violating either unconditional per-use mean budget. The number of channel calls is fixed.

## 1. Optimal forward relative entropy for one use

Let \(\psi_E\) be the two-mode squeezed vacuum with signal and reference occupations \(E\). Write
\[
 \rho^E_1=(\mathcal L\otimes\mathrm{id})(\psi_E),\qquad
 \rho^E_0=\tau_B\otimes\tau_E,\qquad
 F_E=D(\rho^E_1\Vert\rho^E_0).
\]
Here \(\psi_E\) also denotes its density operator and \(D\) is Umegaki relative entropy. For every joint input \(\omega_{AR}\) of signal mean at most \(E\),
\[
 D((\mathcal L\otimes\mathrm{id})(\omega)\Vert
                      \tau_B\otimes\omega_R)\le F_E. \tag{3}
\]
This is the single-mode optimization of [De Palma and Borregaard, Theorem 1](https://arxiv.org/abs/1802.02158). We give the argument keeping track of unconstrained reference dimension.

Enlarge the reference to purify \(\omega\). Relative entropy can only increase. It now depends on the signal marginal \(\xi\) of energy \(e\le E\), not the choice of purification. Let \(\mathcal C\) be the complementary channel obtained by purifying the thermal environment with an auxiliary mode and then applying the attenuator's beam splitter. The quantity to optimize is
\[
 S(\xi)-S(\mathcal C\xi)+g(B)+\eta e\,l(B),\qquad
 g(x)=(x+1)\log(x+1)-x\log x,\quad l(x)=\log(1+1/x).
 \tag{4}
\]
The entropy of return plus purifying reference equals the complementary-output entropy, and \(-\log\tau_B=\log(B+1)I+l(B)\hat n\). These entropies are finite: the signal entropy is bounded by thermal entropy at energy \(e\) and the two complementary output modes have finite mean energies. This does not require subtracting an arbitrary reference entropy.

At fixed \(e>0\), the entropy gain \(S(\mathcal C\xi)-S(\xi)\) is minimized by \(\tau_e\). The complementary covariance of \(\mathcal C\tau_e\), in quadrature units with vacuum variance \(1/2\), has local occupations \(a=(1-\eta)e+\eta y\), \(y=B/(1-\eta)\), and anomalous correlation \(z=\sqrt{\eta y(y+1)}\). A two-mode squeeze puts it into two thermal normal modes. The determinant of
\(\left(\begin{smallmatrix}a+t&z\\z&y+1-t\end{smallmatrix}\right)\)
is concave on \(t\in[0,1]\) with endpoint values \((1-\eta)e(y+1)\) and \((1-\eta)(e+1)y\). These positive endpoint values imply both normal occupations are positive, by the congruence argument in Section 2.

Thus \(-\log\mathcal C\tau_e\) is a quadratic observable. The complement is covariant for signal phase rotations: the beam-splitter environment output rotates with the input and the purifying environment mode rotates oppositely, as is seen by rotating both environment purification modes oppositely in their initial state. The logarithm of the reference is invariant under these rotations. Pulling it back through the Gaussian dilation in quadratic expectations gives a quadratic in input creation and annihilation operators; phase invariance makes it of the form \(c+d\hat n\). Its expectations in \(\xi\) and \(\tau_e\) coincide. The same holds for \(-\log\tau_e\). Subtracting relative entropies now gives
\[
 [S(\mathcal C\xi)-S(\xi)]-[S(\mathcal C\tau_e)-S(\tau_e)]
 =D(\xi\Vert\tau_e)-D(\mathcal C\xi\Vert\mathcal C\tau_e)\ge0
\]
by data processing. At \(e=0\) the signal is vacuum. If \(e<E\), displace the optimizing state \(\tau_e\) by amplitude of modulus \(\sqrt{E-e}\). Its energy becomes \(E\), its entropy is unchanged, and the complementary output is only displaced, so (4) increases by \(\eta(E-e)l(B)\). Applying the fixed-energy optimum at \(E\) proves (3). In particular \(F_E\) is nondecreasing. It is also concave: label a mixture of two optimizing probes by an orthogonal classical flag retained in the reference. Its output divergence is the average of the individual divergences, and (3) bounds it by \(F\) at the mean energy.

## 2. Evaluation and ordering of the two directions

Use \(\rho_i=\rho_i^N\). A centered two-mode Gaussian state with occupations \(a,b\) and real anomalous correlation \(z\) in the usual two-mode squeezing form is represented by the moment matrices
\[
 M(t)=\begin{pmatrix}a+t&z\\z&b+1-t\end{pmatrix},\qquad 0\le t\le1 .
\]
In fact \(M(0)\) is the moment matrix \(\langle v_j^\dagger v_i\rangle\), where \(v=(c,r^\dagger)\). A two-mode squeeze acts by a real congruence \(M(0)\mapsto S M(0)S^\top\), with \(\det S=1\) and \(S\operatorname{diag}(1,-1)S^\top=\operatorname{diag}(1,-1)\). It therefore acts by the same congruence on all \(M(t)\). The choice \(\tanh(2u)=-2z/(a+b+1)\) diagonalizes the entire family to \(\operatorname{diag}(u_1+t,u_2+1-t)\) for thermal occupations
\[
 u_{1,2}=\frac{\sqrt{(a+b+1)^2-4z^2}-1\pm(a-b)}2 .
\]
Our pairs are \((a,b,z)=(B,N,0)\) under the null and \((B+\eta N,N,\sqrt{\eta N(N+1)})\) otherwise. Both matrices \(M_0,M_1\) are strictly positive on the entire interval: the determinant of \(M_1\) is concave, with positive endpoint values \(B(N+1)\) and \(N(B+1-\eta)\); its diagonal entries are positive. All thermal normal-mode occupations are consequently positive.

Using \(g(x)=1+\int_0^1\log(x+t)\,dt\), the Gaussian entropy is \(2+\int_0^1\log\det M(t)\,dt\). To compute cross-entropy, transform the reference state \(j\) and the state \(i\) by the same squeeze that brings \(j\) to thermal normal modes. Each thermal log is affine in the number operator. The occupation difference is multiplied by \(l(u)=\int_0^1(u+t)^{-1}\,dt\); using \(1-t\) for the second mode gives
\[
 D(\rho_i\Vert\rho_j)=\int_0^1
 \left[\operatorname{tr}(M_j^{-1}M_i)-2-\log\det(M_j^{-1}M_i)\right]dt .
 \tag{5}
\]
The integration concerns moment matrices, not the logarithm of the product of the density operators. The states need not commute.

Since \(\operatorname{tr}(M_0^{-1}M_1)-2=\eta N/(B+t)\) and \(\det M_1/\det M_0=1-q(t)\), (5) yields \(F_N=F(N)\). For the directional comparison, let \(\lambda_+\ge\lambda_->0\) be the eigenvalues of \(M_0^{-1/2}M_1M_0^{-1/2}\) at fixed \(t\). Its second diagonal element is one, hence \(\lambda_+\ge1\ge\lambda_-\). The determinant is \(1-q(t)\le1\), so \(\lambda_-\le1/\lambda_+\). The contribution of an eigenvalue to the difference of reverse and forward divergences is
\(h(\lambda)=\lambda^{-1}-\lambda+2\log\lambda\).
It decreases on \((0,\infty)\), with derivative \(-(\lambda-1)^2/\lambda^2\), and \(h(1/\lambda)=-h(\lambda)\). The sum is nonnegative, strictly positive for \(t>0\). Therefore
\[
 0<D(\rho_1\Vert\rho_0)=F(N)<D(\rho_0\Vert\rho_1)<\infty . \tag{6}
\]

## 3. Converse for arbitrary retained memory

For one use, write the two pre-channel states of signal \(A\) and memory \(R\) as \(\omega^i_{AR}\); they need not have common marginals. Put \(\sigma=(\mathcal L\otimes\mathrm{id})\omega^1\). The product-reference identity gives
\[
 D(\sigma\Vert\tau_B\otimes\omega^0_R)
 =D(\sigma\Vert\tau_B\otimes\sigma_R)+D(\sigma_R\Vert\omega^0_R)
 \le F(N)+D(\omega^1\Vert\omega^0). \tag{7}
\]
The first term is bounded by (3) using the true-1 signal marginal; the second by partial trace. For trace-class states on infinite Hilbert spaces the identity holds without subtracting entropies. Compress both subsystems by increasing finite-rank projections, mapping each complement to an orthogonal one-dimensional flag. These trace-preserving channels preserve product references. After embedding in a common enlargement, the compressed states converge in trace norm to the original states. Each divergence converges, by the upper bound from data processing and lower bound from lower semicontinuity of relative entropy (see [arXiv:2302.04809](https://arxiv.org/abs/2302.04809)). Apply the finite-dimensional identity and take limits of the nonnegative terms. This does not require finite reference entropies. Only separable supports of the states are needed.

For a classical record \(x\) with probability laws \(P_i\) and conditional trace-class states \(\omega_i(x)\), the joint divergence is
\[
 D(P_1\Vert P_0)+\int D(\omega_1(x)\Vert\omega_0(x))\,dP_1(x).
\]
For countable labels this is the block-diagonal identity. For continuous labels, take the common dominating measure \(P_1+P_0\); left and right multiplication by the corresponding positive trace-class densities are decomposable over \(x\), and the logarithm of the relative modular operator acts on each fiber. This gives the same integral (or take the limit over finite partitions). The common channel-use operation leaves the classical record laws unchanged. Apply the fiber inequality allowing energy \(E(x)\) there; concavity from Section 1 gives \(\int F_{E(x)}\,dP_1(x)\le F_N\). This covers a branch whose energy exceeds \(N\).

Intervening operations are hypothesis independent and cannot increase relative entropy. Iterating (7) from common initial states bounds the final divergence by \(nF(N)\), as in the one-sided amortization of [Wilde, Berta, Hirche and Kaur, Lemma 38 and Theorem 39](https://arxiv.org/abs/1808.01498). Let \(\alpha=P_0(\text{decide }1)\), \(\beta=P_1(\text{decide }0)\), \(p=(\alpha+\beta)/2\). The binary divergence in the \(1\) to \(0\) order is at least \((1-\beta)\log(1/\alpha)-\log2\). Thus for small \(p\),
\[
 (1-2p)\log[1/(2p)]\le nF(N)+\log2 .\tag{8}
\]
The uniform inequality passes to the infimum over protocols, which is positive for each finite \(n\). If the optimal error tends to zero, (8) gives a limsup exponent at most \(F(N)\); otherwise the exponent cannot exceed this bound either.

## 4. Achieving exponentially small errors under both hypotheses

### Finite confirmation blocks

Fix \(0<r<F(N)\). There are a finite preparation cutoff, a finite output compression, one integer block size \(m\), and for each \(i=0,1\) a binary measurement on the compressed \(m\)-fold outputs whose two outcome laws \(p_i^{(i)},p_{1-i}^{(i)}\) satisfy \(d_i=D(p_i^{(i)}\Vert p_{1-i}^{(i)})>mr\). The two measurements need not agree.

Truncate and renormalize \(\psi_N\) to Schmidt levels \(0,\ldots,J\). Its mean decreases and it converges in trace norm to \(\psi_N\). The return-and-idler states converge to \(\rho_i\). Flag compression to finite dimension on both factors likewise converges to the identity in trace norm in common enlarged spaces. One can send the preparation and receiver cutoffs to infinity together. Lower semicontinuity gives liminf of each directional divergence at least the corresponding value in (6). Hence a common finite preparation and compression have both divergences above \(r\). By the direct part of the [finite-dimensional quantum Stein lemma](https://doi.org/10.1007/BF02100287), for an intermediate \(s\) below both divergences and above \(r\), each sufficiently large \(m\) admits an \(i\)-oriented binary test with acceptance \(a_i\ge1-\delta\) under \(i\) and false acceptance \(b_i\le e^{-ms}\). Its binary divergence is at least \(a_i ms-\log2>mr\) for fixed sufficiently small \(\delta\) and large \(m\). A sufficiently small independent randomization of the outcome ensures strictly positive probabilities for both outcomes under both states while maintaining the margin.

Use the \(i\)-oriented measurement separately on \(\ell\) fresh blocks. Confirm \(i\) if the sum of the log likelihoods \(\log[p_i^{(i)}(y)/p_{1-i}^{(i)}(y)]\) is at least \(\ell mr\); otherwise leave the record inconclusive. Under \(i\) the independent bounded scores have mean \(d_i>mr\), so the inconclusive probability is at most \(e^{-c_i\ell}\) for a fixed \(c_i>0\). Under \(1-i\) the exponentiated sum has mean one, so the wrong confirmation probability is at most \(e^{-\ell mr}\).

### Preliminary choice and final channel use

Both channels factor as pure loss followed by a common quantum-limited amplifier of gain \(G=1+B\), with loss transmissivities \(0\) and \(\lambda=\eta/G\). Multiplying the Gaussian gains and adding the noise covariances verifies the composite field attenuation \(\sqrt{\eta}\) and vacuum output \(\tau_B\). The amplifier conserves number difference in its two-mode squeezing dilation with auxiliary vacuum. Thus on number-state input \(k\) its output photon count is at least \(k\). On vacuum the output is thermal of mean \(B\). Before amplification, loss on number \(k\) gives the binomial count distribution with parameters \(k,\lambda\).

Use \(s_n=\lceil\sqrt n\rceil\) fresh preliminary probes with one photon with probability \(\mu=\min(1,N)>0\), vacuum otherwise. The return zero-count probabilities under the two hypotheses are \(1/G\) and \((1-\mu\lambda)/G\). A midpoint test on the empirical frequencies gives wrong-guess probability at most \(e^{-cs_n}\) under each hypothesis for some \(c>0\). Let \(i\) be that guess. Use its oriented confirmation test on \(\ell_n=\lfloor(n-s_n-1)/m\rfloor\) fresh blocks; fill any unused positions before the last use with vacuum. Given a fixed true hypothesis, conditioning on the guess does not alter these fresh block distributions. The inconclusive probability under either hypothesis is at most
\[
 \epsilon_n=e^{-cs_n}+\exp[-\ell_n\min(c_0,c_1)].\tag{9}
\]
The bound includes all wrong preliminary guesses, irrespective of confirmation.

Exactly one call remains. Send vacuum if confirmed. If inconclusive, send the number state \(K_n=\lceil Kn\rceil\) and threshold the count at \(\lceil\lambda K_n/2\rceil\). Under 0 the false positive is at most \(\exp[-K_n\lambda l(B)/2]\) by the thermal tail. Under 1 the false negative is bounded by the lower tail of \(\operatorname{Binomial}(K_n,\lambda)\), hence at most \(\exp[-K_n\lambda/8]\). These conditional error bounds hold because the last use is independent of earlier results given the hypothesis. Set \(c_*=\lambda\min(l(B)/2,1/8)>0\) and fix \(K>F(N)/c_*\).

The large input is sent only on inconclusive histories, so its unconditional mean is at most \(\epsilon_n K_n\to0\) under each true hypothesis separately. It is at most \(N\) for all sufficiently large \(n\); at smaller \(n\) one can use a vacuum fallback. Every earlier use has mean at most \(N\), even conditioned on the tentative guess. The overall error under either hypothesis is at most \(e^{-\ell_n mr}+e^{-c_*K_n}\). Since \(\ell_nm/n\to1\), the symmetric exponent is at least \(r\). Letting \(r\uparrow F(N)\) and using (8) proves (1). The number of channel calls is deterministic and no call beyond \(n\) is made. No claim is made under a conditional per-record mean bound or a fixed peak photon-number constraint.

## 5. Parallel limitation

Use the common-amplifier representation, as in [Nair and Gu, Eqs. (12)–(13)](https://arxiv.org/abs/2002.12252). Purify an arbitrary parallel input across the signal modes and retained systems. Before amplification, choose the two pure-loss dilations with common vacuum environment. On one signal number \(k\) their overlap operator is \((1-\lambda)^{\hat n/2}\), because the zero-transmissivity output places all input photons in the environment and its overlap is the zero-return term of the other beam splitter. The global overlap is \(\mathbb E[(1-\lambda)^{K_{\rm tot}/2}]\), with \(K_{\rm tot}\) the total signal number. Jensen and \(\mathbb E K_{\rm tot}\le nN\) bound it below by \((1-\lambda)^{nN/2}\). Discarding the environments and applying amplification cannot improve discrimination. The equal-prior pure-state Helstrom error is at least a quarter of the squared overlap, hence \(P_e\ge(1-\lambda)^{nN}/4\). This permits arbitrary parallel entanglement and idlers.

By strict convexity in \(\eta\), comparison with the endpoint chord at 0 and 1 gives \(-\log(1-\eta/(1+B))<\eta\log(1+1/B)\). The positive integral contribution to \(F(N)\) completes the strict separation (2).

## Earlier work and review scope

[De Palma and Borregaard (2018)](https://arxiv.org/abs/1802.02158) and [Wilde et al. (2020)](https://arxiv.org/abs/1808.01498) supply the forward asymmetric-testing optimum and its adaptive converse. One-sided testing with fixed acceptance does not give the equal-prior symmetric exponent. The mathematical advance here is the directional comparison and the fixed-length protocol with a rare final decision, attaining the converse under both per-use unconditional energy budgets. [Pannu et al.](https://arxiv.org/abs/2407.08005) consider a different sequential resource model; [Lalitha and Javidi](https://arxiv.org/abs/2012.00077) consider almost-fixed-length classical tests. The [prior PC-385 issue #152](https://github.com/OpenRSI-Foundation/physics-commons/issues/152) gives an adaptive advantage at one parameter point and its registered existential statement was checked in Lean. Our all-parameter theorem is not that statement. No official checker was run for this contribution. Request written scientific review of (1)–(2).
