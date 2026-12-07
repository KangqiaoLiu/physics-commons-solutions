# Quadratic anticoncentration size for a regularly connected random quantum circuit

Physics Commons [PC-2100](https://openrsi.foundation/openrsi-physics/#commons/p/PC-2100)

## 1. Architecture and main result

Fix an integer local dimension $q\geq 2$ and an even number of sites $n=2m\geq4$. Arrange the sites on a ring and define the two perfect matchings

$$A=\{(1,2),(3,4),\ldots,(n-1,n)\},\qquad B=\{(2,3),(4,5),\ldots,(n,1)\}.$$

At each layer, choose $A$ or $B$ independently with probability $1/2$ and apply independent Haar-distributed unitaries on all its pairs. All gate draws are independent of the matching choices. Within a layer, list the pairs in a fixed deterministic order; the circuit of size $s$ is the first $s$ gates of this infinite random sequence. A complete depth-$d$ circuit has $s=md$ gates. Prepare $|0\rangle^{\otimes n}$ and measure in the computational basis, writing $p_U(x)=|\langle x|U|0^n\rangle|^2$ and

$$Z(n,d)=\mathbb E\sum_x p_U(x)^2,\qquad Z_H(n)=\frac{2}{q^n+1}.$$

The expectation includes both sources of randomness. Write $Z_s(n)$ for the mean collision probability after the first $s$ gates, so that $Z(n,d)=Z_{md}(n)$. Define $d_{\rm AC}$ as the least complete depth with $Z(n,d)\leq2Z_H(n)$ and $s_{\rm AC}$ as the least number of gates with $Z_s(n)\leq2Z_H(n)$, including incomplete layers. All asymptotic results below are for fixed $q$ as $n$ tends to infinity through even integers.

**Theorem.** The architecture is 1-regularly connected in the sense of Definition 5 of Dalzell, Hunter-Jones and Brandão [1]. Let

$$c_q=\frac12\log_2\!\left(\frac{2q^2}{q^2+1}\right)>0.$$

For every fixed $M<\infty$, uniformly over integer $d$ with $|d-c_q n|\leq M$,

$$\frac{Z(n,d)}{Z_H(n)}=1+2^{c_qn-d}+o(1).\tag{1}$$

Consequently,

$$d_{\rm AC}=c_qn+O(1),\qquad s_{\rm AC}=\frac{c_q}{2}n^2+O(n).\tag{2}$$

At $q=2$ the leading gate-count coefficient is $\frac14\log_2(8/5)$. More generally, for every fixed $b>0$, at $d=\lfloor bn\rfloor$,

$$\lim_{n\to\infty}\frac1n\log\frac{Z(n,d)}{Z_H(n)}=\max\{0,(c_q-b)\log2\}.\tag{3}$$

This disproves the regularly connected architecture assertion in Conjecture 1 of [1] and establishes the optimal worst-case order of its Theorem 3. Here and below $\log$ denotes the natural logarithm, except when a base is explicitly displayed.

## 2. Verification of regular connectivity

Consider any nonempty proper subset of sites and any observed prefix of the gate sequence of positive probability. Write its length as $t=km+j$, where $0\leq j<m$. The next previously unstarted complete layer after the current layer occupies gate indices $t+m-j+1$ through $t+2m-j\leq t+n$. Hence the next $n$ gates contain a complete layer whose matching choice is independent of the prefix. Since the ring formed by $A\cup B$ is connected, at least one of the two matchings contains an edge crossing the given subset. The independent choice of matching for the complete layer crosses the cut with probability at least $1/2$. Thus the condition holds with $r=1$, uniformly in the observed prefix and system size. For even $n\geq4$, the architecture uses only nearest-neighbor gates and each site participates in exactly one gate per complete layer. To define the architecture for all system sizes $n\geq2$, use the sole pair $(1,2)$ at every step when $n=2$. For odd $n\geq3$, use an open chain with the two matchings $A=\{(1,2),(3,4),\ldots,(n-2,n-1)\}$ and $B=\{(2,3),(4,5),\ldots,(n-1,n)\}$, chosen independently with equal probability at each layer. Their union is connected and each layer contains $m=(n-1)/2$ gates, so the same prefix argument applies since $2m=n-1<n$. This defines a 1-regularly connected architecture family for every $n\geq2$; the even-size subsequence alone gives the quadratic lower bound and refutes the universal conjecture.

## 3. Reduction to a binomial distribution of alternating layers

Let $R_d$ be the number of maximal runs of identical matchings in the first $d\geq1$ layers. The initial fair bit and its successive exclusive-or differences are independent fair bits: the map from the original sequence to the initial bit and its differences is a bijection. Hence

$$R_d=1+\operatorname{Binomial}(d-1,1/2).$$

In particular,

$$\Pr(R_d=r)=2^{-(d-1)}\binom{d-1}{r-1},\qquad 1\leq r\leq d.\tag{4}$$

Within each run, all gates act on disjoint pairs of a fixed matching. The product of independent Haar unitaries on one pair is Haar, so every run is exactly equivalent in distribution to one complete layer. The resulting layers alternate; their gates are independent conditional on the matching sequence. The two possible initial matchings are related by translation. If $F_r(n)$ is the expected collision probability for the ordinary deterministic alternating ring circuit of $r$ layers, then

$$Z(n,d)=\sum_{r=1}^d2^{-(d-1)}\binom{d-1}{r-1}F_r(n).\tag{5}$$

## 4. Exact first two moments and monotonicity with alternating depth

The Haar second moment of a pure state in dimension $D$ gives expected computational-basis collision probability $2/(D+1)$. The independent pairs in the first layer therefore give

$$F_1(n)=\left(\frac{2}{q^2+1}\right)^m.\tag{6}$$

For the second layer, use the identity $\mathbb E_V[(V^\dagger)^{\otimes 2}D_{q^2}V^{\otimes 2}]=(I+S)/(q^2+1)$, where $D_{q^2}=\sum_{j=1}^{q^2}|jj\rangle\langle jj|$ is the two-copy measurement operator and $S$ exchanges both copies of the pair. Expanding over choices of pair swaps in the second matching expresses the conditional collision probability as $(q^2+1)^{-m}$ times the sum of the purities of the reduced input states on every union of second-layer pairs. The first-layer state is a tensor product of independent Haar pure states on its pairs. The contribution from a first-layer pair is one if both or neither of its sites are in that union, and is the mean one-site purity $u=2q/(q^2+1)$ if exactly one is present. The latter value follows from the Haar pure-state second moment $(I+S)/(q^2(q^2+1))$ on the pair, contracted against a single-site swap. The first and second matchings interleave on the ring, so the sum over unions is the trace of the $m$th power of the two-by-two matrix with diagonal entries one and off-diagonal entries $u$. Thus

$$F_2(n)=\frac{(1+u)^m+(1-u)^m}{(q^2+1)^m},\qquad
\frac{F_2}{F_1}=\left(\frac{1+u}{2}\right)^m+\left(\frac{1-u}{2}\right)^m.\tag{7}$$

Since $0<u<1$, there is a constant $\eta_q>0$ such that $F_2/F_1\leq2e^{-\eta_q n}$; one may take $\eta_q=-\frac12\log((1+u)/2)$.

For completeness, every alternating depth satisfies

$$Z_H(n)\leq F_{r+1}(n)\leq F_r(n),\qquad r\geq1.\tag{8}$$

To prove this, work with the two-copy measurement operator backwards through the gates. After the last complete layer, it is a nonnegative linear combination of tensor products of single-site identity and swap operators. Write each such product as $S_J$ for the subset of swapped sites $J$. Haar averaging on a pair leaves $S_J$ invariant when both or neither site is swapped; otherwise it replaces the two-site factor by $q/(q^2+1)$ times the sum of the two factors with neither or both sites swapped. The coefficient is obtained by projecting onto the pair identity and full swap using their Hilbert–Schmidt inner products. All coefficients remain nonnegative and their sum is nonincreasing because $2q/(q^2+1)<1$. Every $S_J$ has expectation one in the doubled pure product input, so the coefficient sum equals the collision probability. Translation invariance allows the last matching to be fixed when comparing alternating depths. Appending an earlier layer therefore proves the upper inequality in (8).

For the lower inequality, global Haar averaging commutes with each pair Haar average in the sense that composing them in either order leaves the global Haar average unchanged. The expectation of $S_J$ in a globally Haar-random doubled pure state is a subsystem purity, which is at most one. Applying this observation to the nonnegative expansion of the averaged measurement operator gives $Z_H\leq F_r$.

## 5. The finite-size lower bound and the sharp crossover

Set $L_n=F_1/Z_H$. Equation (6) yields

$$L_n=\frac{1+q^{-n}}2\left(\frac{2q^2}{q^2+1}\right)^m=\frac{1+q^{-n}}2\,2^{c_q n}.$$

The event of no change of matching has probability $2^{1-d}$. Its contribution to $Z/Z_H$ is exactly

$$\Pr(R_d=1)L_n=(1+q^{-n})2^{c_q n-d}.\tag{9}$$

Equations (5) and (8) imply the stronger finite-size lower bound

$$\frac{Z(n,d)}{Z_H}\geq1+(1+q^{-n})2^{c_q n-d}-2^{1-d}.\tag{10}$$

In particular, every depth $O(\log n)$ has exponentially large normalized mean collision probability. This already gives the counterexample, independently of any convergence theorem for the alternating architecture.

To derive the matching upper asymptotics, use Theorem 1 (Theorem 9 in Appendix D) of [1], which gives

$$1\leq \frac{F_r}{Z_H}\leq1+\exp[-a_q(r-r_*)]\quad(r\geq r_*),$$

$$a_q=\log\frac{q^2+1}{2q}>0,\qquad r_*=a_q^{-1}[\log n+\log(e-1)]+1.$$

Take $k_n=\lceil r_*+2a_q^{-1}\log n\rceil$. For every $r\geq k_n$ the normalized collision probability differs from one by at most $n^{-2}$. For $2\leq r<k_n$, use (7) and (8). At depth $d=bn+O(1)$ for fixed $b>0$, (4) gives

$$\Pr(2\leq R_d<k_n)\leq2^{1-d}k_n d^{k_n}=\exp[-d\log2+O((\log n)^2)].$$

The contribution from these intermediate run counts is therefore bounded by

$$2L_n\exp[-\eta_q n-d\log2+O((\log n)^2)].\tag{11}$$

For $|d-c_q n|\leq M$, (11) vanishes exponentially, while $\Pr(R_d\geq k_n)\to1$. Combining the three ranges of $R_d$ proves (1). For any fixed positive $b$, the same decomposition, together with (9) and (8), gives (3). All estimates for the crossover are uniform for bounded offsets from $c_qn$.

For the upper bound on $d_{\rm AC}$, take $d=\lceil c_qn\rceil+2$, at which (1) is less than two for all sufficiently large $n$. For the lower bound, (9) alone excludes every positive integer $d<c_qn-2$. To address incomplete layers, let $s=m(d-1)+j$ for $1\leq j\leq m$. When $d\geq2$, the event that all $d$ matching choices are identical has the same probability $2^{1-d}$; after the first complete layer, additional gates on any subset of the same disjoint pairs preserve their independent Haar distributions. Thus $Z_s(n)/Z_H(n)\geq(1+q^{-n})2^{c_q n-d}$ also holds for this incomplete circuit. For $0<s<m$, its collision probability is $(2/(q^2+1))^s\geq F_1$ because the untouched sites remain in product basis states; the zero-gate collision probability is one. These bounds exclude all gate counts less than $m(c_q n-3)$ for large $n$. The complete-layer upper bound then proves (2) for the unrestricted gate count.

## 6. Physical mechanism and a typical-schedule comparison

Repeated gates on a fixed pair continue to randomize that pair but cannot transmit information to other pairs. For circuits that use just one matching, the state has no entanglement between distinct pairs, and its collision probability is exponentially larger than that of a globally Haar-distributed state. These circuits have exponentially small probability in the depth, rather than in the total number of gates. Equating the two exponential rates gives $c_qn$.

This mechanism can be separated from the typical matching schedule. At depth $d=\lceil K\log n\rceil$ with any fixed $K> 6/a_q$, the binomial law and a Chernoff bound imply $\Pr(R_d\geq k_n)\to1$; conditional on such a schedule the gate-averaged collision probability is already within $n^{-2}$ of the Haar value in relative terms. Yet the average over all schedules diverges relative to the Haar value by (9). The logarithmic-depth statement here concerns the conditional gate average, and does not assert concentration of individual gate realizations. The construction shows why a uniform probability of crossing each cut in $O(n)$ gates is insufficient to control the ensemble-averaged second moment. The separate question concerning ordinary deterministic two-dimensional brickwork remains open in this contribution.

## 7. Consequence for relative-error state 2-designs

For complete layers the circuit ensemble is invariant under multiplication by product single-site unitaries at the output, since the last layer contains an independent Haar unitary on each pair. In particular, output symmetry makes the mean fourth power of each computational-basis amplitude identical, so the collision probability used in [2] is $q^{-n}Z(n,d)$ and its normalized ratio is the same as ours. Thus the theorem of Heinrich, Haferkamp, Roth and Helsen [2] applies: a normalized collision probability at most $1+\delta$ guarantees a relative-error approximate state 2-design with error at most $2(q^n+1)\delta/[(q^n-q)(1-q^{-1})]$. Conversely, a relative-error state 2-design with error $\varepsilon$ has $Z/Z_H\leq1+\varepsilon$, by applying the definition to the two-copy measurement operator.

For any fixed $0<\varepsilon<1$, define the relative-error state-design depth as the smallest complete depth for which, for every positive semidefinite operator $A$ on two copies, the difference between $\operatorname{Tr}(A\,\mathbb E[(U|0^n\rangle\langle0^n|U^\dagger)^{\otimes2}])$ and the corresponding Haar expectation has absolute value at most $\varepsilon$ times that Haar expectation. The factor in the sufficient bound above is bounded independently of $n$ for fixed $q$. Equation (1) and the finite-size lower bound (9) therefore give this depth as $c_qn+O(1)$, with the constant in $O(1)$ allowed to depend on $q$ and $\varepsilon$. This consequence concerns relative-error state designs; it does not require a claim about unitary designs.

## References

[1] A. M. Dalzell, N. Hunter-Jones and F. G. S. L. Brandão, *Random Quantum Circuits Anticoncentrate in Log Depth*, PRX Quantum **3**, 010333 (2022). https://doi.org/10.1103/PRXQuantum.3.010333 ; https://arxiv.org/abs/2011.12277 . Definition 5, Conjecture 1, and Theorems 1, 3 and 9.

[2] M. Heinrich, J. Haferkamp, I. Roth and J. Helsen, *Anticoncentration Is (Almost) All You Need*, Phys. Rev. Lett. **137**, 050601 (2026). https://doi.org/10.1103/z3mp-5gml ; https://arxiv.org/html/2510.23719v2 . Theorem 1 (state designs).
