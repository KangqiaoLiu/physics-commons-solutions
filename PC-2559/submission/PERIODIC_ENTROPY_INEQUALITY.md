# The finite-size entropy budget from a weak periodic density

**Result.** Let the finite chain and periodic law be those of FIXED_SIZE_PERIODIC_MOMENTS.md, and let \(\mu\) be its unforced Gibbs law at \(T=T_\ell\). At fixed size the periodic invariant law has a relative density \(f(t,x)\). Write \(\langle\cdot\rangle\) for integration with \(dt/\theta\,d\mu(x)\) and let \(P=\langle b(t)p_n f\rangle\). Then
\[
 \frac{\gamma}{2}\sum_{i=1}^n
    \big\langle (f-R_i f)(\log f-\log R_i f)\big\rangle
 +4\lambda T\big\langle |\partial_{p_0}\sqrt f|^2\big\rangle
 \le \frac{P}{T}.                                                     \tag{E1}
\]
The logarithmic term is taken in its nonnegative extended sense at zero. The partial derivative in (E1) exists weakly. This is an entropy **inequality**, not a claim of a smooth relative density or exact differentiation of its untruncated entropy. It suffices for the power estimate, the vanishing bath and flip dissipation, and the boundary and bulk entropy budget in the conditional microscopic notes. Only the existence of a periodic weak density and the integrability of \(p_n\) under that law are needed here.

## 1. A justified truncated chain rule

Write \(a=\lambda T\), \(S=\gamma\sum_i(R_i-I)\), \(c=b(t)p_n/T\) and \(\mathcal L_{\rm bath}=\lambda(T\partial_{p_0}^2-p_0\partial_{p_0})\). Here \(A\) is the Hamiltonian vector field. The distributional adjoint equation relative to \(\mu\) is
\[
 \partial_t f = (-A-b(t)\partial_{p_n}+\mathcal L_{\rm bath})f+Sf+cf.   \tag{E2}
\]
Indeed \(A\) is skew for \(\mu\), the bath and flips are symmetric, and the adjoint of \(b(t)\partial_{p_n}\) is \(-b(t)\partial_{p_n}+c\). All coefficients and their first spatial derivatives are bounded locally, uniformly in phase. Relative densities are in \(L^1\) locally with respect to \(dt\,dx\), since the Gibbs density is strictly positive on compact sets.

Convolve \(f\) in the spatial variables with a nonnegative, radial, compactly supported smooth mollifier. The convolution commutes with the constant-coefficient second derivative and every \(R_i\). The resulting \(f_\epsilon\) solves (E2) with an extra residual \(r_\epsilon\to0\) in local \(L^1(dt\,dx)\). For completeness, for a spatial vector coefficient \(v\) the transport commutator on a compact set is
\[
 (v\cdot\nabla f)_\epsilon-v\cdot\nabla f_\epsilon
  =\int (v(y)-v(x))\cdot\nabla\kappa_\epsilon(x-y) f(y)\,dy
   -\int\kappa_\epsilon(x-y)(\nabla\cdot v)(y) f(y)\,dy .
\]
The operators are uniformly bounded from \(L^1\) on a slightly larger compact set to \(L^1\) on the original set, by the first derivative bound and \(\int |z||\nabla\kappa_\epsilon(z)|\,dz=O(1)\). On smooth \(f\) they tend to zero. Local \(L^1\) approximation gives the assertion for \(f\), also integrated over the compact phase circle. The multiplication commutator for \(c\) tends to zero by local Lipschitz continuity in space. No regularity of \(f\) beyond local \(L^1\) was used here.

Choose smooth convex \(\Phi\) with \(\Phi(0)=\Phi'(0)=0\), \(0\le \Phi''(z)\le 1/z\) for \(z>0\), and \(\Phi''\) supported on a compact subset of \((0,\infty)\). Set
\[
 \Psi(z)=z\Phi'(z)-\Phi(z)=\int_0^z s\Phi''(s)\,ds,\qquad
 \eta(z)=\int_0^z \sqrt{\Phi''(s)}\,ds.
\]
In particular \(0\le\Psi(z)\le z\), \(\eta(z)\le2\sqrt z\), and \(\Phi'\) and \(\eta\) are bounded. The mollified equation has time derivative in local \(L^1\), so the time chain rule for bounded \(\Phi'\) applies. Integrate over a period against \(\chi_M(H)\Phi'(f_\epsilon)\), where \(\chi_M(H)=\chi(H/M)\) is smooth, nonnegative, nonincreasing in \(H\), equals one for \(H\le M\), and is zero for \(H\ge2M\). The left time derivative integrates to zero by periodicity. The diffusion term yields the loss \(a\chi_M|\partial_{p_0}\eta(f_\epsilon)|^2\); the term \(S\) gives the symmetrized truncated flip loss. The cutoff is invariant under both \(A\) and each flip. Integrating the drive by parts under \(\mu\) combines the resulting Gibbs derivative with \(cf_\epsilon\Phi'(f_\epsilon)\), giving \(c\chi_M\Psi(f_\epsilon)\).

At fixed \(M\) the residual tested against \(\Phi'\) tends to zero. The multiplication and jump terms converge in \(L^1\) on the support of \(\chi_M\); their integrands are continuous functions of \(f_\epsilon,R_i f_\epsilon\) with linear growth, and these variables converge in local \(L^1\). The diffusion loss is lower semicontinuous in \(\epsilon\) because bounded Lipschitz \(\eta(f_\epsilon)\) converges strongly in local \(L^2\), and a bounded derivative norm on smaller compact subsets gives a weak derivative there. This proves
\[
\begin{split}
 a\langle\chi_M|\partial_{p_0}\eta(f)|^2\rangle
 +\frac{\gamma}{2}\sum_i
 \langle \chi_M(f-R_i f)(\Phi'(f)-\Phi'(R_i f))\rangle
 \le {}&\langle \chi_M c\Psi(f)\rangle\\
 &+\langle \Phi(f)(b(t)\partial_{p_n}+\mathcal L_{\rm bath})\chi_M\rangle .
\end{split}                                                         \tag{E3}
\]
This argument only localizes the test, not the true dynamics or weak equation.

## 2. Removing the cutoffs

On \(M\le H\le2M\) the force and bath derivatives of \(\chi_M\) appearing in (E3) are bounded by constants independent of \(M\ge1\), since \(p_i^2\le2H\). Outside that shell they vanish. As \(\Phi(f)\le \|\Phi'\|_\infty f\), their contribution tends to zero. The term with \(c\) is dominated by \(|b(t)p_n|f/T\). Monotone convergence for the two loss terms then removes \(\chi_M\).

Take a sequence of such \(\Phi_m\) with \(\Phi_m''(z)\uparrow1/z\) for \(z>0\), by a smooth increasing cutoff near zero and smooth decreasing cutoff at large \(z\). Then \(\Psi_m(z)\uparrow z\), \(\eta_m(z)\uparrow2\sqrt z\), and the truncated flip loss increases to the logarithmic flip loss. The right side of (E3), after \(M\to\infty\), tends to \(P/T\) by domination, including signed \(b(t)p_n\). Also \(\eta_m(f)\to2\sqrt f\) strongly in joint \(L^2(dt/\theta\,d\mu)\), and its \(p_0\) derivative norms are bounded by (E3). Weak compactness and local distributional identification of the derivative finish (E1).

The bath integration by parts subsequently used for conditional Gibbs limits follows directly from this weak derivative: \(\partial_{p_0}f=2\sqrt f\,\partial_{p_0}\sqrt f\) locally in \(L^1\), by the one-coordinate Sobolev chain rule. With unbounded local factors, truncate first, then use their moments and the Fisher bound in Cauchy–Schwarz. The absolute continuity and moments in the fixed-size note provide the weak density and integrability required here. This does not make the moments uniform in length.
