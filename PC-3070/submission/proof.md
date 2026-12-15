# PC-3070: Static quadratic transport from reversible Markov jump dynamics

## Result

On a finite connected undirected graph with positive fixed edge lengths \(\ell_e\), let \(d\) be the shortest-path metric and \(p,q\) strictly positive probability distributions. Fix any duration \(\tau>0\). The admissible protocols are deterministic piecewise-continuous rates, positive in both directions on every edge and zero elsewhere. Each protocol has finite positive upper and lower edge-rate bounds, not required to be uniform over protocols. Instantaneous detailed balance is required with respect to a positive time-dependent equilibrium distribution, not necessarily the actual population. Let \(S=\sum_{\text{jumps}}\ell_e\) be the length of a sample trajectory. We prove
\[
\inf_{k:\rho(0)=p,\rho(\tau)=q}\mathbb E_k S^2
=W_2(p,q)^2:=\min_{\pi\in\Pi(p,q)}\sum_{ij}d(i,j)^2\pi_{ij}.
\tag{1}
\]

For one orientation of each edge, put \(f_e=\rho_i k_{ij}\), \(g_e=\rho_j k_{ji}\), \(J_e=f_e-g_e\), \(F_e=\log(f_e/g_e)\), \(m_e=J_e/F_e\), with \(m_e=f_e\) at equality. Define
\[
 \Sigma_e=\int_0^\tau J_e F_e\,dt,\qquad M_e=\int_0^\tau m_e\,dt,\qquad
 B_{\rm edge}=\sum_e\ell_e\sqrt{\Sigma_e M_e}\coth\left(\tfrac12\sqrt{\Sigma_e/M_e}\right).
\]
The zero-force summand is \(2\ell_e M_e\). Entropy is in units of Boltzmann's constant. Then
\[
 \inf_k \mathcal C_{\rm th}(k)=W_2(p,q)^2,\qquad
 \mathcal C_{\rm th}=\operatorname{Var}_k(S)+B_{\rm edge}^2 .
\tag{2}
\]
The one-vertex case is trivial. The cost uses a trajectory-level kinetic statistic as well as integrated dissipation and mobility. No controller can address particles by origin or path history. The infimum need not be attained at finite rates.

## 1. Lower bound and a schedule without origin labels

Every sample path satisfies \(S\ge d(X_0,X_\tau)\), and its endpoint law is a coupling of \(p,q\). This gives the lower bound in (1).

Take an optimal quadratic transport plan \(\pi\) and dual potentials \(\alpha_i,\beta_j\) satisfying \(\alpha_i+\beta_j\le d(i,j)^2\), with equality wherever \(\pi_{ij}>0\). The same linear-programming duality holds for positive subprobabilities of equal mass. For each positive entry choose one simple shortest path. Process complete paths consecutively in nondecreasing order of source potential \(\alpha_i\), with arbitrary tie-breaking. An entry of mass \(w\) calls for transferring \(w\) across each edge of its path, sequentially. Each pulse transfers the requisite fraction of the entire population at the departure vertex without distinguishing particles. A zero-length path is booked as complete with no pulse.

At departure \(v\) on the path \(i\to j\), let \(a=d(i,v)\) be the travelled length and \(b=d(v,j)>0\) the remaining length. If \(a>0\), then
\(\alpha_v\le b^2-\beta_j<(a+b)^2-\beta_j=\alpha_i\);
hence original local source mass was already dispatched. If \(a=0\), any unserved local source mass has travelled length zero. For a previously completed path \(h\to v\) of length \(c\), dual equality gives
\(c^2=\alpha_h+\beta_v\le\alpha_i+\beta_v\le a^2\), so \(c\le a\). Interchanging equal positive masses between the two destinations cannot improve the plan. By the triangle inequality,
\[
 (a+b)^2+c^2\le a^2+d(h,j)^2\le a^2+(c+b)^2.
\]
As \(b>0\), this gives \(a\le c\), hence \(a=c\). Inducting on pulses, all mass present at each departure has the prescribed travelled length. The actual endpoint coupling may differ from the bookkeeping plan, but its length histogram is identical and the final law is \(q\). Thus the ideal schedule achieves the quadratic optimum using only the current vertex as the control variable.

## 2. Strictly positive reversible rates and exact endpoints

Write \(\ell_*=\min_e\ell_e\). Let \(K\to\infty\), \(\eta=e^{-K\ell_*/2}\) and \(\delta=e^{-K\ell_*}\). Apply the ideal schedule to the subprobabilities \(p'=p-\eta\mathbf1,\ q'=q-\eta\mathbf1\) and add \(\eta\) at every site in all planned marginals. The reserve-subtracted optimum differs from the original by \(O(\eta)\): adding the removed mass on the diagonal gives one inequality; for the other, scale an original optimal plan by \(1-C\eta\) with \(C\ge1/\min_i\{p_i,q_i\}\), and couple the remaining nonnegative submarginals of equal mass \(O(\eta)\) at cost at most the squared diameter per unit mass.

There are at most \(P=|V|^2(|V|-1)\) positive pulses. Divide the prescribed time into equal intervals for these pulses. For a pulse \(u\to v\) of mass \(w>0\) over \([0,h]\), prescribe
\[
 \rho_u(t)=\rho_u(0)e^{-\lambda t},\qquad
 \lambda=h^{-1}\log\frac{\rho_u(0)}{\rho_u(0)-w},\qquad
 \rho_v(t)=\rho_v(0)+\rho_u(0)-\rho_u(t).
\]
Other marginals are constant. All marginals are at least \(\eta\); \(\lambda=O(K)\). The desired current \(J(t)=\lambda\rho_u(t)\) integrates to \(w\).

Remove the edge \(uv\) for an auxiliary Dirichlet problem on the other edges with unit conductances. Put \(H_u=1,H_v=0\) and make \(H\) harmonic elsewhere. Each component meets a Dirichlet vertex even when the removed edge is a bridge, and \(0\le H_i\le1\). Put \(C_{uv}=\sum_{j\sim u,\ j\ne v}(1-H_j)\). Restore the edge and set
\[
 z=\frac1{e^{K\ell_{uv}}-1},\quad b_i=z+H_i,\quad
 c_{uv}=J(1-\delta C_{uv}),\quad c_e=J\delta\quad(e\ne uv),\qquad
 k_{ij}=\frac{c_{ij}b_i}{\rho_i}.
\]
All conductances are positive for large \(K\) and symmetric. The equilibrium law proportional to \(\rho_i/b_i\) obeys detailed balance. The actual net currents are \(c_{ij}(H_i-H_j)\). Harmonicity gives zero divergence at every other vertex, and the principal conductance compensates the side current so the divergence at \(u,v\) is exactly the prescribed one. Uniqueness of the master equation gives the specified marginals, and concatenation gives exactly \(q\). The functions \(\rho_i(t)\) used in the rates are precomputed, not measurements or feedback. For each finite \(K\) the rates on each positive pulse are bounded above and below by positive constants. When \(p=q\), arbitrarily small positive equilibrium rates suffice.

## 3. Control of the unbounded second moment

First compare to a reference chain which uses only the principal forward rate \(J/\rho_u=\lambda\) in each pulse. Its marginals are the prescribed marginals. Its jump probability from \(u\) during the pulse is \(w/\rho_u(0)\). Without the reserve the ideal fraction would be \(w/r\), where \(r=\rho_u(0)-\eta\ge w\). The reference splitting changes \(w\eta/(r+\eta)\le\eta\) of the unreserved mass and can transfer at most \(\eta\) of the reserve. The joint distributions of vertex and accumulated length thus differ by \(O(P\eta)\) in total variation by iteration. Both chains have at most \(P\) jumps in this comparison.

Between actual and reference chains, the time integral of the maximum per-state rate difference is
\(O(\eta^{-1}(\delta+e^{-K\ell_*}))=O(\eta)\), since \(\int J=w\) in each pulse. A common-clock coupling agrees except with probability \(O(\eta)\). Let \(R\) count actual jumps other than the principal forward jump of the current pulse. Its intensity is bounded by a deterministic integrable function with integral \(O(\eta)\); thus it is dominated by a Poisson variable of mean \(O(\eta)\). Repeated principal forward jumps within one pulse require intervening other jumps, so \(S\le\ell_{\max}(P+2R)\). On \(R=0\), the squared cost discrepancy is bounded by a constant times the coupling discrepancy probability. On \(R\ge1\), the Poisson second-moment tail contributes \(O(\eta)\). This establishes second-moment convergence rather than just weak convergence, and proves (1).

## 4. Thermodynamic variational representation

At each edge-time point,
\[
 f_e+g_e=m_e\sqrt{x_e}\coth(\sqrt{x_e}/2),\qquad x_e=F_e^2.
\]
The function \(g(x)=\sqrt{x}\coth(\sqrt{x}/2)\) is concave on \(x\ge0\): the partial fraction expansion of coth writes it as a positive constant plus a sum of positive multiples of \(x/(x+c)\), with \(c>0\). Jensen's inequality on each edge with weight \(m_e/M_e\), and the jump compensator, give \(\mathbb E S\le B_{\rm edge}\). Thus \(\mathcal C_{\rm th}\ge\mathbb E S^2\ge W_2^2\).

For the constructed family let \(L_K=\sum_{\rm pulses} w\ell_{uv}\), uniformly bounded. On a principal edge \(|F_e|=K\ell_e\). On each other edge of that pulse, \(|F_e|\le K\ell_{uv}\), and the mobility is at most the larger flux \(O(J\delta)\). Integrating and using \(\int J=w\) on each pulse gives
\[
 \Sigma:=\sum_e\Sigma_e=K L_K+O(K\delta),\qquad
 M_2:=\sum_e\ell_e^2 M_e=L_K/K+O(\delta),\qquad
 \mathbb E S=L_K+O(\delta+e^{-K\ell_*}).
\]
As \(\coth y\le 1+1/y\) for \(y>0\), Cauchy–Schwarz gives
\[
 B_{\rm edge}\le\sum_e \ell_e(\sqrt{\Sigma_e M_e}+2M_e)
 \le\sqrt{\Sigma M_2}+2\sum_e\ell_e M_e .
\]
The first term tends to \(L_K\) up to an error tending to zero, and the second tends to zero, since \(\ell_*>0\). Combined with the lower bound by \(\mathbb E S\), this shows \(B_{\rm edge}-\mathbb E S\to0\). Equation (1) therefore gives (2). For \(p=q\), arbitrarily small positive equilibrium rates make both costs tend to zero.

## Scope and earlier results

This is an affirmative solution of the broad public variational question, with a trajectory-level kinetic observable. It is not a purely time-local additive action or a function solely of the unordered time distribution of the one-way fluxes. Squaring the accumulated trajectory length includes cross terms between different times. The existing negative results in [#236](https://github.com/OpenRSI-Foundation/physics-commons/issues/236) and [#490](https://github.com/OpenRSI-Foundation/physics-commons/issues/490) therefore remain valid in their respective cost classes. No claim is made to have rerun or passed their registered Lean theorem.

The source is [Vu and Saito, Phys. Rev. X 13, 011013 (2023), Sec. VIII](https://doi.org/10.1103/PhysRevX.13.011013) ([arXiv](https://arxiv.org/abs/2206.02684)). The earlier first-moment \(W_1\) representation does not establish the quadratic formula above. For context see [Léonard, Ann. Probab. 44, 1864–1915 (2016)](https://doi.org/10.1214/15-AOP1012) on graph-distance optimal transport and limiting Markov paths, and [Dechant, J. Phys. A 55, 094001 (2022)](https://arxiv.org/abs/2110.01141) on dissipation and jump activity. These are distinct from the present fixed-metric quadratic objective.

Request written scientific review. The proof concerns strictly positive endpoints, freely controlled positive rates and fixed finite graphs; it does not impose uniform bounds on rates, driving or entropy production across protocols.
