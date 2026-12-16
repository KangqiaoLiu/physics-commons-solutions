# A finite Bell obstruction with 36 lossy inputs

## Result and conventions

For PC-852 with unit source emission, let Alice have efficiency $\eta$ and
Bob have efficiency one. Then

$$
\eta_{\rm one}^\star \le
\frac{112271808\cdot 10^{15}}{180002420851136069977008}
<0.623723878097.
$$

This improves the decimal upper endpoint 0.624395630124 in issue #653 by
0.000671752027. It does not identify the critical efficiency. No claim is
made about improving the equal-detector case or about facet status.

Use spin values $+1,-1$ and assign the value zero to a miss. For axes $x_i,y_j$
the four double-click cells are $\eta(1-ab\,x_i\cdot y_j)/4$; the two cells
with only Bob clicking are $(1-\eta)/2$ each; the remaining cells vanish.
Consequently $E[A_iB_j]=-\eta x_i\cdot y_j$ and $E[|A_i|]=\eta$.
These are unconditional moments, not conditional statistics of coincidences.

## Functional and classical optimization

The data arrays `alice` and `bob` give vectors as integer quadruples
$(u,v,w,d)$ denoting $(u,v,w)/d$ with $d>0$ and $u^2+v^2+w^2=d^2$.
There are 36 Alice labels and 1260 Bob terms. Repeated axes are permitted:
one may evaluate a probability table repeatedly at the same setting.
Let $W$ be `weights` (Bob rows, Alice columns), and $p$ be `fees`. Score

$$
 S=-\sum_{j,i} W_{ji} E[A_i B_j]-\sum_i p_i E[|A_i|].
$$

For each hidden variable, sample the finitely many responses independently
from the specified local kernels. Averaging these deterministic assignments
reproduces each pair law by locality. This step requires neither joint
measurability over the sphere nor any restriction on hidden losses. It is
safe even to allow different answers at repeated labels. Given a ternary
Alice string $a$, maximizing each Bob term takes the opposite sign of
$(Wa)_j$ (either sign at zero); allowing Bob misses cannot increase it.
The exact labelled deterministic maximum is therefore

$$
L=\max_{a\in\{-1,0,1\}^{36}} F(a),\qquad
F(a)=\|Wa\|_1-\sum_i p_i|a_i|.
$$

The `witness` attains **112271808**. The upper bound is recomputed as follows.

1. Every signed permutation in `symmetries` uses one-based absolute indices;
   entry $-k$ means take the negative of coordinate $k$. The verifier checks
   bijectivity, preservation of the first six coordinates as a set, invariance
   of the fees under the unsigned permutation, and invariance of the entire
   multiset of signed-permuted rows. Thus the same action on $a$ preserves
   $F$: the matrix action is orthogonal and its inverse preserves the same
   multiset. Global negation also preserves $F$. No symmetry of the rounded
   measurement geometry is assumed.
2. For **each** of the 729 ternary prefixes of length six, take the largest
   lexicographic image under the checked actions and global signs. There are
   21 different results. Every completion maps to a completion of its selected
   image. Group closure is unnecessary.
3. Number positions from zero. Let $T_k$ be the maximum when all positions
   before $k$ are zero. Set $T_{36}=0$. For a partial string $b$ supported
   before $k$ and any remaining suffix $c$, disjoint support and the triangle
   inequality give $F(b+c)\le F(b)+T_k$. Prune only when this is no larger
   than a value already attained. Otherwise try all three next values.
4. Compute $T_k$ backwards for $k=35,\ldots,6$. The zero branch has known
   maximum $T_{k+1}$ and the negative branch is equivalent to the positive
   branch by global negation. Searching the positive branch uses only later,
   already proved suffix bounds. Finally search all 21 prefixes, starting
   with the attained witness value. The result equals that value.

The integer ranges are checked before native execution. The sum of absolute
matrix entries is 759391140 and the fee sum is 142677480. Each is below
$10^9$; a partial norm plus a suffix bound is below $2\cdot10^9$. These
bounds protect signed 32-bit arithmetic. In the Python recursion each field
occupies a 32-bit lane biased by $2^{31}$. No partial update crosses a lane
boundary. Removing the high bit and complementing the low 31 bits plus one
on negative lanes yields the absolute values. Reduction modulo $2^{32}-1$
sums these lanes exactly since the sum is smaller than the modulus.

## Singlet calculation

Substitution gives $S=\eta Q$ with
$Q=\sum_j\sum_i W_{ji}x_i\cdot y_j-\sum_i p_i$.
For each row the verifier evaluates the inner sum as a rational number,
multiplies by $10^{15}$ and rounds **down** to an integer. After subtracting
the scaled fees the sum is 180002420851136069977008. This establishes a
strictly positive lower bound for $10^{15}Q$ (non-strict inequality in the
bound itself). Thus every feasible efficiency is at most the fraction in the
statement. Its strict decimal upper bound is obtained by integer division
at twelve decimal places and adding one unit. Passing to a supremum preserves
the non-strict rational bound. An all-directions model must restrict to these
finite labels, so this is not merely an estimate for a discretized problem.

## Discovery and comparisons

The search used the rotational icosahedral group. Alice's two starting sets
were the unoriented orbits of $(0,1,(1+\sqrt5)/2)$ and
$(0,\cos(0.125),\sin(0.125))$ in radians. For fixed axes the optimization
minimized a local epigraph with quantum slope normalized to one. Trial rows
were expanded through the 60 rotations. Numerical work included linear
programming on restricted strategy sets and smooth optimization of the
maximum over active ternary assignments. Alternating best responses supplied
new constraints. Two row families were combined, then rounded to integers;
alternating normalized weighted sums refined the axes before rational
stereographic parametrization. An integer C++17 branch search tested the
result. No heuristic separation oracle, floating-point optimum, initial
geometry, or presumed symmetry is trusted in the proof.

The six-axis comparison in #305 helped distinguish a restriction on the
lossy side from one on the perfect side. #410 concerns the particular A44
test. The comparison to #653 uses its posted result, not its certificates.
Only the new upper bound is verified here.

- [Problem proposal and table, #235](https://github.com/OpenRSI-Foundation/physics-commons/issues/235)
- [Six-axis result, #305](https://github.com/OpenRSI-Foundation/physics-commons/issues/305)
- [A44 enclosure, #410](https://github.com/OpenRSI-Foundation/physics-commons/issues/410)
- [Comparison intervals, #653](https://github.com/OpenRSI-Foundation/physics-commons/issues/653)
