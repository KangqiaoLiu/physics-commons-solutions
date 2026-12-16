# PC-697 | What would establish the direct-cascade spectrum?

The question asks for the Kolmogorov–Zakharov scaling of a stationary, forced and damped nonlinear Schrödinger field on a growing torus. Its two proposed tests measure different properties. A shell estimate fixes the total wave action in a frequency band. A bound on every mode also limits how that total is distributed inside the band. This distinction matters even for a radial spectrum with no missing modes.

## 1. The precise ambiguity

The [public statement](https://openrsi.foundation/openrsi-physics/#commons/p/PC-697) says “the mean squared Fourier amplitude decays like |k|^(−d), equivalently the mean wave action in each dyadic shell” is bounded above and below. The expectation of a Fourier coefficient at an individual wavevector and the average over wavevectors in a shell are potentially different meanings of “mean.” Only the second meaning, with a specified normalization, gives an equivalence by counting. A solver proving a shell bound needs to know whether the first meaning would also have to be established.

The cited [Bedrossian preprint, v2](https://arxiv.org/pdf/2306.03251v2#page=20) and [accepted manuscript](https://iopscience.iop.org/article/10.1088/1361-6544/ad3794/ampdf) formulate Conjecture 1(5) as bounds for sums over bands. The modewise expression earlier in §6 motivates that formulation. No reverse estimate controlling every mode by shell sums is included in item (5). The source displays closed shells on both ends. Here we follow the card's half-open partition. Our change of spectrum can also be made away from the shared endpoints, so no conclusion relies on that convention.

## 2. Normalizing the volume

Let $V=(2\pi\lambda)^d$ be the volume, $k\in\lambda^{-1}\mathbb Z^d$ the wavevector, and $\mu$ the probability law of the field. Define

$$
a_k=V^{-1/2}\int u(x)e^{-ik\cdot x}\,dx,
\quad
u(x)=V^{-1/2}\sum_k a_k e^{ik\cdot x},
\quad
n(k)=\mathbb E_\mu |a_k|^2.
$$

This choice uses an orthonormal basis for unnormalized volume. It agrees with the volume convention of [Grande and Hani, Eq. (2.16)](https://arxiv.org/pdf/2407.10711v2), after accounting for their $2\pi$ in the phase. On $A_R=\{k:R\le |k|<2R\}$ let

$$
W(R)=\frac{1}{2V}\sum_{A_R} n(k).
$$

By Parseval, $W(R)$ is the expected contribution to $\frac{1}{2V}\int |u|^2 dx$, the volume-averaged wave action used on page 2 of the Bedrossian preprint. The above normalization is **proposed for the card**. Appendix A of the preprint defines the integral transform $\widehat u_B(k)=\int u(x)e^{-ik\cdot x}dx$. For that transform the formula is $W(R)=(2V^2)^{-1}\sum_{A_R}\mathbb E_\mu|\widehat u_B(k)|^2$. The unweighted sum displayed in Conjecture 1(5), if read literally in Appendix A notation, differs by $2V^2$. A series coefficient $c_k=V^{-1}\widehat u_B(k)$ instead gives $W(R)=\frac12\sum_{A_R}\mathbb E_\mu|c_k|^2$. These are different large-volume scalings.

Write $f\asymp g$ for uniform upper and lower comparison by fixed positive constants. The lattice count $M_R=\# A_R$ satisfies $M_R\asymp(\lambda R)^d$ for large $\lambda R$, by Riemann sums on the unit annulus. Consequently,

$$
W(R)\asymp1
\quad\Longleftrightarrow\quad
M_R^{-1}\sum_{A_R}n(k)\asymp R^{-d}.
$$

The same calculation works with specified multiplicative corrections on a shell. Bounds $n(k)\asymp |k|^{-d}$ at **every** wavevector imply this estimate; the converse needs further input, such as uniform comparability within each shell. Radial dependence by itself provides no such comparison.

## 3. A radial test with identical quadratic observables

The following construction preserves the shell integrals with weights $1,|k|^2,|k|^4$ exactly. Thus even knowledge of the shell wave action, kinetic energy and the two quadratic damping sums (weights $1+|k|^2$ and $|k|^2+|k|^4$) leaves the issue unresolved.

Take dyadic $R\ge4$ and $\lambda$ a positive power of two so $N=\lambda R$ is divisible by eight. This subsequence suffices to test a claimed general equivalence. In every tested shell use the positive radial baseline $n_0(k)=R^{-d}$, which is uniformly comparable to $|k|^{-d}$. In units of $R$, choose the four sets of radii

$$
B_0=[1,5/4),\quad B_1=[5/4,3/2),\quad
B_2=[3/2,7/4),\quad B_3=\{15/8\}.
$$

Use $B_i$ also for the corresponding mode sets. The sphere $B_3$ contains axial lattice points. Keep the baseline elsewhere. Put $t_k=|k|^2/R^2$ and form the columns

$$
v_i=\sum_{k\in B_i}(1,t_k,t_k^2)^\top,\qquad
D_i=\det(v_0,\ldots,\widehat v_i,\ldots,v_3)
$$

where the hat omits the column. Multilinearity gives each $D_i$ as a sum of positive Vandermonde determinants: three radii from increasing bands give three strictly increasing values of $t$. Hence $D_i>0$. Cofactor expansion gives

$$
\sum_{i=0}^3 b_i v_i=0,\qquad b=(-D_0,D_1,-D_2,D_3).
$$

On $B_i$ replace $n_0(k)$ by

$$
n_1(k)=n_0(k)\left(1+(1-2^{-R})\frac{b_i}{\max(D_0,D_2)}\right).
$$

All factors are positive. In an entire band, either $B_0$ or $B_2$, the ratio is $2^{-R}$. Furthermore, $D_3\gtrsim N^{3d}$: restrict to three separated interior subintervals, each containing order $N^d$ points, where each Vandermonde has a positive uniform lower bound. Each of $D_0,D_2$ is at most a constant times $N^{2d}\# B_3$, as $t_k\in[1,4)$. Fixing the first $d-1$ integer coordinates gives at most two last coordinates on the sphere, so $\# B_3=O(N^{d-1})$. The enhancement on $B_3$ therefore grows at least as a positive constant times $N$. Both the upper and lower modewise bounds fail along $\lambda=R\to\infty$ even with fixed powers of logarithms of $R$ or $\lambda$. Yet, shell by shell,

$$
\sum_{A_R}|k|^{2p} n_1(k)=\sum_{A_R}|k|^{2p} n_0(k),\qquad p=0,1,2 .
$$

For closed shells, leave the radius $1$ unchanged and use the open interval $(1,5/4)$ in the first column. This keeps all common endpoints unchanged. A shell arbitrarily far from either end of a growing range can be chosen.

Both spectra are realized by taking independent centered circular complex Gaussian coefficients of the indicated variances. At each volume take any finite dyadic range and identical rapidly decreasing positive tails beyond it. The resulting random fields are smooth, translation invariant in law and symmetric under the orthogonal symmetries of the lattice. The observations concern second moments. They impose neither a nonlinear flux law nor invariance under the driven nonlinear equation. In particular, these laws are **not** proposed as counterexamples to the stationary conjecture. An implication peculiar to stationary NLS solutions would itself require an argument.

## 4. Recommended repair and reproducibility

Use the shell estimate for $W(R)$ above as the primary question, state which logarithmic factors are admissible, and use the equivalent shell average if desired. Treat individual-mode control as a stronger, separate question. If the intended object instead is the literal unweighted Appendix A sum, name that observable and state its volume dependence explicitly. Neither repair needs a change to the equation, the limits, or the requirement of stationarity.

Run **python3 check_moments.py** using Python 3 with assertions enabled. The script enumerates integer wavevectors in each half-open shell, grouping by reflection symmetry. It replaces $t$ by $|m|^2$ for $m=\lambda k$, which rescales all minors equally. It checks the determinant signs, positivity, exact minimum ratio and all three moment identities using integer arithmetic. The reference output is in CHECK.log. The finite tests illustrate the analytic construction and make no assumptions about measured NLS spectra.
