# A cylinder core for the equilibrium half-chain generator

**Purpose.** A weak stationary response calculation tests the infinite-chain generator on local observables only. To use the equilibrium resolvent to identify that response, the testing class needs to be a core, not merely dense in L². The following argument verifies this for the same equilibrium half-line dynamics used in BOUNDARY_RESPONSE.md. It applies at each fixed T>0 and is independent of estimates on the driven stationary state.

Use the unforced half-line stationary Gibbs dynamics (the infinite dynamics and the Gibbs state are as in BOUNDARY_RESPONSE.md). Let \(L\) be its closed \(L^2(\mu_T)\) contraction generator. Smooth compactly supported functions of the first finitely many positions and momenta belong to \(D(L)\) and give the local formal generator: use the local Dynkin formula, invariance, and strong continuity to pass from the time integral of the generator to the strong L² derivative at zero. For each such function, the formal image is square integrable despite the bond immediately outside its support. Strong continuity itself follows from finite coordinate path continuity in probability at zero, stationarity, and density of bounded cylinders. Denote this cylinder test class by \(\mathcal C\).

## Smooth truncation and two estimates

For \(M\) larger than the support of \(h\in\mathcal C\), retain sites \(0,\ldots,M\) with a free right boundary. Replace each internal bond force \(V'(r)\) by a smooth force \(v_R(r)\) that agrees on \(|r|\le R\), satisfies \(|v_R(r)|\le C(1+|r|^3)\), and has derivative \(|v_R'|\le C(1+R^2)\) everywhere. For instance multiply \(V'\) by a fixed smooth cutoff in \(r/R\) that vanishes for \(|r|\ge2R\). Let \(P_s^{M,R}\) be the finite process with those forces and the same flips. It is considered on the full equilibrium space through its cylinder functions. No invariant measure of this approximate process is needed.

1. On a bounded time interval \(0\le s\le t\), conditioning on Poisson flips, the flow derivatives admit the deterministic bounds
\[
 |\partial_{p_j} P_s^{M,R}h|,\ |\partial_{q_j}P_s^{M,R}h|
 \ \le\ C_h\sum_{\ell\ge (j-J)_+}\frac{(C_k(1+R^2)t)^\ell}{\ell!},
\]
where \(h\) is supported in sites \(0,\ldots,J\). To bound a given block of the derivative, use the time-ordered series of the variational ODE between flips. The Jacobian blocks are banded in site index, with a uniformly bounded matrix of block norms of row sum \(C_k(1+R^2)\). Flips multiply the derivative by diagonal block isometries and do not increase the envelope or reduce the required number of nearest-neighbor steps. The number of starting coordinates in \(\nabla h\) is fixed, absorbed in \(C_h\). The bound survives averaging over flips, by dominated differentiation. In particular the derivative at site \(M\) is superpolynomially small when \(R=M^b,\ 0<b<1/2\).
2. The infinite equilibrium Gibbs law of each bond stretch is stochastically dominated in absolute value by the isolated-bond law, by the even log-concave marginal argument in TEMPERATURE_DEPENDENCE.md. At fixed \(T\) this gives
\[
 \|(V'-v_R)(q_{i+1}-q_i)\|_{L^2(\mu_T)}
 \le C_T e^{-c_T R^4},
\]
uniformly in \(i\). Indeed the force difference vanishes inside the cutoff, and its squared polynomial growth on the tail is absorbed into the quartic exponential. The stretch at the cut has uniformly bounded sixth moment by the same argument.

Let \(L_{M,R}\) denote the approximate generator acting on cylinder functions. The only differences on \(P_s^{M,R}h\) are internal force changes and the missing bond at site \(M\). The preceding bounds and the triangle inequality imply, uniformly on \(0\le s\le t\),
\[
 \|(L-L_{M,R})P_s^{M,R}h\|_2
 \le C_{h,T}(M+1)e^{-c_T R^4+C_k(1+R^2)t}
    +C_{h,T}\sum_{\ell\ge M-J}\frac{(C_k(1+R^2)t)^\ell}{\ell!}
 \longrightarrow0 .
\]
Here \(R=M^b\) ensures the first term vanishes by \(R^4\) domination and the second by Stirling at \(M-J\) with \(R^2=o(M)\).

## Resolvent range

For each fixed \(M,R,t\), the bounded smooth local functions \(P_s^{M,R}h\) and their finite-time integrals are in the graph closure of \(\mathcal C\). To justify that intermediate step, multiply in the \(2(M+1)\) local coordinates by smooth radial cutoffs tending to one. The derivative bound, polynomial local generator coefficients and Gibbs moments give graph convergence by dominated convergence. Radial cutoffs commute with flips. First derivatives suffice for this generator; a compact \(C^1\) function is also approximable in the same graph norm by smooth mollification. The map \(s\mapsto P_s^{M,R}h\) is differentiable in \(L^2(\mu_T)\) there with formal derivative \(L_{M,R}P_s^{M,R}h\): the finite-state-clock flow formula gives the backward equation, and bounded derivatives and polynomial moment majorants on each bounded interval pass the pointwise equation to L².

Take \(\lambda>0\) and \(g_{M,t}=\int_0^t e^{-\lambda s}P_s^{M,R}h\,ds\) in that graph closure. Then \((\lambda-L)g_{M,t}\) equals \(h-e^{-\lambda t}P_t^{M,R}h\) plus a term tending to zero as \(M\to\infty\), by the preceding bound. For every \(M\), \(\|P_t^{M,R}h\|_2\le\|h\|_\infty\), regardless of its invariant measure. Thus for any accuracy first take \(t\) large and then \(M\) large to approximate \(h\) by the range of \(\lambda-L|_{\mathcal C}\). This range is dense because \(h\) ranges over a dense class. Since the closed operator \(L\) is the generator of a contraction semigroup, its resolvent at real \(\lambda>0\) is bounded. Dense range of \(\lambda-L|_{\mathcal C}\) is therefore equivalent to \(\mathcal C\) being a graph core. This argument does not use a mixing rate of the full dynamics.

The same construction applies to \(L^*\), reversing Hamiltonian drift and retaining the flips. Equilibrium momentum reversal also conjugates \(L\) to \(L^*\) and preserves \(\mathcal C\). One can separately project the core to even and odd sectors under total momentum reversal. The estimates do not give an \(L^2\) bound on arbitrary driven likelihood ratios.

## The graph norm of the squared generator

The same leakage estimate holds after applying one \(L\), needed when a weak Fourier functional is bounded only in the graph norm. Here are the extra derivative details rather than an assumption about a squared core.

Condition on the clocks. Let \(U(t,s)\) denote the first variational propagator in position-momentum blocks. Its exponentially weighted row norm
\(\sup_x\sum_y e^{|x-y|}|U(t,s)_{xy}|\)
is at most \(\exp(C_k(1+R^2)(t-s))\) by the weighted banded Jacobian estimate and the block-diagonal isometry of each flip. The Hessian of the drift is also local, with entries bounded by a polynomial in \(1+R\). The second variational propagator is obtained by integrating \(U(t,s)\) acting on the drift Hessian evaluated on two first variations from time zero. In the bound weight the first input distance, leaving the second unweighted. The triangle inequality for distances and locality of the Hessian bound the resulting weighted sum over both inputs by \(\operatorname{poly}_t(1+R)\exp(C_{k,t}(1+R^2))\). Thus any second derivative of \(P_s^{M,R}h\) involving the far site \(M\) has an extra \(e^{-(M-J)}\) factor, while all unweighted first and second derivatives are bounded by the exponential without that factor. Conditional flow differentiation and averaging are justified by the deterministic bounds.

Take a smooth truncation whose first derivative also agrees with that of \(V'\) on \(|r|\le R\). The interior force difference and its first derivative have \(L^q\) norm \(\le C_{T,q}e^{-c_{T,q}R^4}\), for any fixed finite \(q\), uniformly in the bond. Applying \(L\) to each product of a force error and a derivative of the approximate observable adds only one derivative, polynomial Gibbs-integrable local coefficients, and a sum of at most \(M+2\) flips acting on bounded derivatives. Hölder's inequality retains an exponential \(e^{-c_T R^4}\). The missing bond term and its first derivative have polynomial moments and are multiplied by first or second derivatives at the far site, retaining the factor \(e^{-(M-J)}\). Therefore, for bounded time and \(R=M^b,\ 0<b<1/2\),
\[
 \sup_{0\le s\le t}\|(L-L_{M,R})P_s^{M,R}h\|_{D(L)} \longrightarrow 0.
\]
The graph approximations by local radial cutoffs now use derivatives up to order two and include the extra sites on which \(L^2\) acts. For fixed \(M,R,t\) bounded derivatives and polynomial coefficient moments still give dominated convergence, hence \(P_s^{M,R}h\) and its finite time integrals are in the \(L^2\)-graph closure of the cylinders (that is, closure for the graph of the **operator \(L^2\)**).

For the weak propagation argument it suffices to fix \(t\). Graph Duhamel follows by applying the semigroup to \(P_s^{M,R}h\), using the bounds above; \(P_t\) is also contractive in graph \(D(L)\). It gives \(P_s^{M,R}h\to P_s h\) in that norm, uniformly over the bounded time interval. A test identity on \(D(L^2)\) cylinders can therefore be integrated on the approximate trajectories and sent to the limit with no squared-generator core assumption. If a graph core for \(L^2\) is desired, the same argument used for \(\lambda-L\) works in the space \(D(L)\): at fixed \(t\) let \(M\to\infty\) first so the endpoint term is \(e^{-\lambda t}P_t h\), and then let \(t\to\infty\) using graph contractivity. The \(\lambda-L\) resolvent on \(D(L)\) maps to \(D(L^2)\) with bounded graph inverse. The cylinder class is dense in \(D(L)\) by the first part. This proves the squared core as well.
