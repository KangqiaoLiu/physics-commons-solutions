# High-energy observability and fixed-size moments for the driven β-FPUT chain

Independent derivation, 2026-12-17. Model: Darshan–Iacobucci–Olla–Stoltz, [arXiv:2507.11319v2](https://arxiv.org/html/2507.11319v2), §2.1. Their stationary-limit formulation assumes a finite-size periodic invariant cycle. This note proves existence of a periodic family with all polynomial moments in the β-FPUT model at hand and uniqueness for smooth periodic forcing. The constants are allowed to depend on length. This does not prove the volume-uniform moment hypothesis (M).

## 1. Model, nonexplosion, and energy

Fix \(n\ge1\), \(k,\lambda,T_\ell>0\), and finite flip rate \(\gamma\ge0\). Let \(q_i,p_i\), \(0\le i\le n\), be the positions and momenta and \(r_i=q_i-q_{i-1}\) for \(1\le i\le n\). At the left end there is Langevin friction \(\lambda\) and Brownian coefficient \(\sigma=\sqrt{2\lambda T_\ell}\). Every site \(i\ge1\) flips \(p_i\) at rate \(\gamma\) according to independent Poisson clocks independent of the Brownian motion. Write \(b(t)\) for the bounded periodic driving force at the right; it may include \(n^{-1/2}\). Define
\[
 H=\frac12\sum_{i=0}^{n}p_i^2+\frac{k}{2}\sum_{i=0}^{n}q_i^2
   +\sum_{i=1}^{n}\left(\frac{r_i^2}{2}+\frac{r_i^4}{4}\right).
\]
Flips leave \(H\) unchanged, and Itô's formula gives
\[
 dH = [\lambda (T_\ell-p_0^2)+b(t)p_n]\,dt+\sigma p_0\,dB_t.          \tag{1}
\]
The upper drift of \(X=\sqrt{1+H}\) is bounded by a constant and its diffusion coefficient is bounded by \(\sigma/\sqrt 2\). On a fixed interval of length \(\tau>0\),
\[
 \sup_{t\le\tau} X_t\le X_0+C\tau+\sup_{t\le\tau}|M_t|,
 \qquad
 \Pr\{\sup_{t\le\tau}|M_t|>u\}\le 2e^{-c_\tau u^2},                  \tag{2}
\]
where \(M\) is the continuous martingale in the Itô equation for \(X\). Derive this first up to energy cutoffs; because \(H\) is proper, the bound gives nonexplosion and removes the cutoffs. The estimates are uniform in the starting state and forcing phase.

Take \(E=H_0\to\infty\), set \(P_i=p_i/\sqrt E\), and let
\[
 L_E=\sup_{t\le\tau}\left|H_t/E-1+\lambda\int_0^t P_0(u)^2\,du\right|.
\]
Uniformly in the starting state of energy \(E\), with probability tending to one,
\[
 \sup_{t\le\tau} H_t\le2E,\qquad L_E\le E^{-1/8},\qquad
 \sup_{t\le\tau}|B_t|\le E^{1/8}.                                   \tag{3}
\]
Indeed the first condition follows from (2). Stopped when \(H>2E\), the absolute deterministic remainder in \(H_t/E\) is \(O(E^{-1/2})\) and the martingale has quadratic variation \(O(E^{-1})\). Doob's inequality plus the first condition gives the second, and a Brownian maximal bound gives the third. The same uniform statement holds conditionally on no flips: the Brownian law is unchanged and the stopped proof also applies to the diffusion without flips.

## 2. High-energy bath observability on the no-flip event

There are \(c_n,E_n>0\), with \(c_n<1/(2\lambda)\), such that every trajectory in (3) with no flips on \([0,\tau]\) and \(E\ge E_n\) satisfies
\[
 \int_0^\tau P_0(t)^2\,dt\ge c_n .                                  \tag{4}
\]
Suppose that a sequence with \(E\to\infty\) meets these conditions but the integral tends to zero. Use the same initial \(E\), not a new normalization, throughout each trajectory. Now (3) gives \(H_t/E\to1\) uniformly. Put \(R_i=r_i/E^{1/4}\) and \(Q=\bar q/\sqrt E\), where a bar is the arithmetic mean over sites. These variables and \(P_i\) are uniformly bounded on (3).

Divide \([0,\tau]\) into full intervals of length \(E^{-1/4}\) and one leftover. On a full interval, rescale time as \(s=E^{1/4}(t-t_j)\). In integral form, \((R,P)\) is an \(o(1)\) uniform perturbation on \(0\le s\le1\) of
\[
 \dot R_i=P_i-P_{i-1},\qquad
 \dot P_i=R_{i+1}^3-R_i^3,\qquad R_0=R_{n+1}=0.                     \tag{5}
\]
In the second equation the harmonic pinning and drag are \(O(E^{-1/4})\), the quadratic bonds \(O(E^{-1/2})\), the bounded force \(O(E^{-3/4})\), and the Brownian increment is at most \(2\sigma E^{-3/8}\) in supremum norm after normalization. These bounds hold independently of the interval and starting point when \(n\) is fixed. The flow of (5) from each bounded start stays on a compact sublevel of its conserved \(\frac12\sum P_i^2+\frac14\sum R_i^4\). Grönwall's inequality gives a uniform \(o(1)\) approximation by this flow on each interval.

For a starting shape \(z=(R,P)\), define \(\mathcal O(z)=\int_0^1(P_0^{z}(s))^2\,ds\) along (5). This function is continuous. If \(\mathcal O(z)=0\), then \(P_0\equiv0\), so \(\dot P_0=R_1^3\) implies \(R_1\equiv0\), and then \(\dot R_1=P_1-P_0\) implies \(P_1\equiv0\). Repeating gives \(z=0\). Thus \(\mathcal O\) has a positive minimum on every subset \(\{\frac12\sum P_i^2+\frac14\sum R_i^4\ge\delta\}\) of the single compact sublevel containing all normalized starting shapes. Also \(E^{-1/4}\sum_j\mathcal O(z_j)=\int_0^\tau P_0^2+o(1)\) uniformly. The total time in intervals beginning above quartic free energy \(\delta\) therefore vanishes; the remaining intervals have energy at most \(\delta\) under (5), plus the uniform \(o(1)\) error. The leftover interval vanishes in duration. Sending \(E\to\infty\) and then \(\delta\downarrow0\) gives
\[
 \int_0^\tau\Big(\sum_i P_i(t)^2+\sum_i R_i(t)^4\Big)\,dt\to0.        \tag{6}
\]

Because \(\dot Q=\bar P\), (6) shows \(Q(t)-Q(0)\to0\) uniformly. For fixed \(n\),
\[
 H_t/E=\tfrac12\sum_i P_i^2+\tfrac14\sum_i R_i^4+
          \tfrac{k(n+1)}2Q^2+O_n(E^{-1/2}),
\]
using \(|q_i-\bar q|\le n\max_j |r_j|\). Along a subsequence \(Q\) thus tends uniformly to a constant \(Q_*\) with \(k(n+1)Q_*^2/2=1\). But summing the momentum equations with no flips gives, in distributions on \((0,\tau)\),
\[
 \dot{\bar P}=-kQ-\frac{\lambda}{n+1}P_0+
     \frac{b(t)}{(n+1)\sqrt E}+\frac{\sigma}{(n+1)\sqrt E}\dot B .
\]
The left-hand side tends to zero by (6); the last three terms on the right tend to zero by (6), bounded force, and (3). This forces \(Q_*=0\), a contradiction. The sequence argument proves the uniform constants in (4).

## 3. Fixed-size invariant family and moments

Use \(\tau=\theta\), the driving period. No flips in the full interval has probability \(\alpha_n=e^{-n\gamma\theta}\). This is independent of \(B\), and (3) holds with conditional probability \(1-o(1)\). There is therefore an event \(G_E\) of probability at least \(\alpha_n(1-o(1))\) on which \(H_\theta\le(1-\lambda c_n/2)E\). On all trajectories (2) gives
\(\mathbb E\big[((1+H_\theta)/(1+E))^m-1\big]_+\to0\) uniformly at every finite \(m>0\). The positive part is taken before expectation. Combining the two estimates yields
\[
 P_{s,s+\theta}(1+H)^m\le(1-\delta_{m,n})(1+H)^m+C_{m,n},
 \qquad 0<\delta_{m,n}<1,                                          \tag{7}
\]
uniformly in the starting phase \(s\). Tightness of Cesàro iterates at one fixed phase follows from (7) and properness. The evolution is Feller from local continuous dependence and (2). A weak Cesàro limit is invariant under the one-period kernel and has each finite moment by (7) and lower semicontinuity. Propagate it through the period to obtain the periodic family. The moments between skeleton times follow from (2).

There is also a stretched exponential moment at fixed size. On \(G_E\), \(e^{\eta(X_\theta-X_0)}\to0\) for every fixed \(\eta>0\). On the complement, Cauchy–Schwarz and (2) bound its expectation by
\[
 (1-\alpha_n/2)^{1/2}\left(\sup_{X_0,s}\mathbb E e^{2\eta(C\theta+\sup |M|)}\right)^{1/2}.
\]
The bound is strictly below 1 at sufficiently small \(\eta>0\), since the second factor tends uniformly to one as \(\eta\downarrow0\). This gives (7) with \(e^{\eta\sqrt{1+H}}\) in place of a polynomial. No volume-uniform \(\eta\) is asserted.

## 4. Uniqueness for smooth forcing

The no-flip diffusion is hypoelliptic and controllable over a period. The constant diffusion vector field is \(\sigma\partial_{p_0}\). Bracketing \(\partial_{p_i}\) with the drift gives \(\partial_{q_i}\) up to left-site drag. Bracketing \(\partial_{q_i}\) with the drift gives a combination of \(\partial_{p_{i-1}},\partial_{p_i},\partial_{p_{i+1}}\); the coefficient of the not-yet-reached term is \(V''(r_{i+1})>0\). Induct in the smooth local module of brackets to obtain all \(2(n+1)\) state directions. Hörmander's theorem gives absolute continuity of the kernel on each positive no-flip interval. Conditioning on each finite list of flip times and applying this to the positive final subinterval gives absolute continuity for the full kernel.

To see positivity in the no-flip component, choose a smooth rightmost trajectory \(q_n(t)\) and determine the other trajectories recursively from right to left:
\[
 q_{i-1}(t)=q_i(t)-(V')^{-1}\big(V'(r_{i+1}(t))-kq_i(t)
                  +\mathbf1_{i=n} b(t)-q_i''(t)\big),\quad r_{n+1}=0.
\]
The derivative with respect to the highest jet of \(q_n\) at each step is a product of positive \(((V')^{-1})'\) factors. Thus any prescribed initial and terminal states are matched by choosing the two endpoint jets of \(q_n\) through order \(2n+1\), using polynomial Hermite interpolation. The scalar left control then makes the prescribed \(q_0(t)\) solve the controlled bath equation. The controls constructed this way depend smoothly on the terminal state, so the fixed-start endpoint map has surjective derivative at the resulting control. The Ben Arous–Léandre controllability criterion gives a positive no-flip density; localize coefficients around the compact controlled paths if necessary. See [Léandre, *Positivity theorem for a general manifold*](https://www.idescat.cat/sort/sort291/29.1.2.leandre.pdf) for the smooth-control positivity criterion. The full kernel contains the positive no-flip component with weight \(\alpha_n>0\). Thus every invariant measure is equivalent to Lebesgue measure. Distinct ergodic invariant measures would be mutually singular, so the one-period law is unique.

## Scope

This finite-size result holds for the actual stochastic model, not a harmonic approximation. The compactness minimum in (4) depends on chain size and the probability of the no-flip event explicitly decays with size. The proof therefore does not control high-momentum tails uniformly in length. The entropy identities subsequently used in thermodynamic arguments still need a justification or stated regularity hypotheses.
