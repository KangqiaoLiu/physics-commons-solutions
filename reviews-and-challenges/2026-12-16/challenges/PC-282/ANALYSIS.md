# What the cited Bell tests certify for PC-282

The two models in this problem differ at the level of the hidden responses. A conditional distribution may obey all observed nonsignalling conditions even though a hidden two-party response lets the first output depend on the second input. The distinction changes which inequalities a researcher may use. In fact the witness cited for nearly symmetric pure states has bound zero in one model and reaches its algebraic maximum one in the other. A three-qubit quantum table below realizes the discrepancy even when all the Hardy zero-probability constraints are enforced.

## The two models and the record

For parties with inputs $x$ and outputs $a$, write $S_2$ for convex mixtures of the products $P_U(a_U|x_U,\lambda)P_V(a_V|x_V,\lambda)$ over nonempty bipartitions $U|V$. Here $\lambda$ includes any selector of the cut, is independent of the inputs, and the factors are arbitrary conditional probability distributions. This is the model explicitly specified in the Founding Collection statement. In $NS_2$ each of the two factors must also be nonsignalling among its own parties, for each hidden variable. Requiring nonsignalling only of the final table is weaker. The distinction and strict separation of sets are established in [Bancal et al.](https://arxiv.org/abs/1112.2626v2). The general distinction is old. The point of this check is to identify its effect on the specific evidence listed in the record.

The [frozen catalogue snapshot](https://github.com/OpenRSI-Foundation/openrsi-physics/blob/0b07f11fc0d78fce32d67dea256a6d49658694c4/data/commons_founding.json), entry PC-000282, uses unqualified language about genuine multipartite nonlocality in two entries of its settled list, but explicitly qualifies the block model elsewhere. A reader applying the definition in the question to all entries would infer unsupported special cases.

1. In Wójcik et al., [New J. Phys. **28**, 064504 (2026)](https://doi.org/10.1088/1367-2630/ae6e96), Eqs. (6)–(7) give a factorization. Theorem 3 uses (11), equivalently (15), to infer genuine multipartite nonlocality. The cited improved inequality comes from Stachura et al. [arXiv:2406.14078v3](https://arxiv.org/abs/2406.14078v3), whose definitions around (6)–(7) impose nonsignalling on each hidden block; see also (26) and (30). Whichever convention one reads into the terse factorization, this witness certifies exclusion of $NS_2$ and cannot certify exclusion of $S_2$ via the stated bound.
2. Contreras-Tejada et al. [arXiv:2004.01722v4](https://arxiv.org/abs/2004.01722v4), Theorem 2, establish the multicopy statement with within-block nonsignalling, and in their conclusion (p. 5) explicitly distinguish dropping that hypothesis. The cited result changes **two** conditions of PC-282, not just the number of copies.
3. Yu and Oh [arXiv:1306.5330](https://arxiv.org/abs/1306.5330) already receive the appropriate qualifier in this record. The same qualifier should accompany the related Hardy tests and the multicopy entry. The [source problem](https://oqp.iqoqi.oeaw.ac.at/bell-inequalities-many-questions-a-few-answers/) (32C) and Gisin's [questions 9 and 13](https://arxiv.org/abs/quant-ph/0702021v2) provide historical context. The precise quantifiers here come from PC-282 itself.

## Sharp bounds for this witness

Let $0$ denote the all-zero string and $e_i$ the bit string with a single one at party $i$. For $n\ge3$ with binary inputs and outputs define the probability functional
$$
 H_n=P(0|0)-\sum_{i=1}^n P(e_i|e_i)-\sum_{i=2}^n P(0|e_1+e_i).
$$
This is Eq. (15) above. Under a product term in $NS_2$, take the block $U$ containing party 1 and choose any $j$ in the other block $V$. Write $a,b,c$ for the probabilities in $U$ of all-zero output at zero input, output $e_1$ at input $e_1$, and zero output at input $e_1$, with strings restricted to the block. Nonsignalling from 1 to the other members gives $b+c\ge a$: the other members' marginal probability of outputting zero is independent of the input at 1. For $V$ take the analogous $d,e,f$ at party $j$, giving $e+f\ge d$. Hence
$$
 ad\le bd+ae+cf.
$$
Indeed, if $b\ge a$ or $e\ge d$, this follows from the first two terms. Otherwise $cf\ge(a-b)(d-e)$. These three costs are among the penalties in $H_n$, so $H_n\le0$ for every term and every convex combination. The strategy that outputs ones everywhere reaches zero.

For $S_2$ take parties 1 and 2 together; at inputs $00,01,10,11$ let their ordered outputs be $00,10,01,10$, respectively. All other parties return zero. The zero input yields the all-zero output. At either singleton input on the pair, its output is the opposite singleton; singleton inputs outside the pair cannot return a one. Every double input in the second sum produces a nonzero pair output. Thus $H_n=1$, the largest algebraically possible value. This example uses allowed hidden signalling. The next example dispenses with any observable signalling.

## An exact quantum table in the overlap

Take the normalized pure state
$$
 |\psi\rangle=(32|000\rangle+|111\rangle)/\sqrt{1025}.
$$
It is permutation invariant and has Schmidt rank two across each cut. Every party uses the following real orthonormal measurement bases, with the first ket assigned to output zero:
$$
 x=0:\quad (1,-8)/\sqrt{65},\ (8,1)/\sqrt{65};\qquad
 x=1:\quad (1,2)/\sqrt 5,\ (-2,1)/\sqrt5 .
$$
When the three chosen unnormalized vectors are $(m_i,n_i)$ the Born probability is
$$
 \frac{(32\prod_i m_i+\prod_i n_i)^2}
 {1025\prod_i(m_i^2+n_i^2)}.
$$
At a singleton penalty the numerator amplitude is $-64+64=0$; at a double-input penalty it is $32-32=0$. At all-zero input and output it is $32-512=-480$. Therefore
$$
 H_3=\frac{480^2}{1025\cdot65^3}=\frac{9216}{11259625}>0.
$$
The table obeys all observed nonsignalling constraints and violates the $NS_2$ bound. To verify membership in $S_2$, draw a row below with probability equal to the integer weight divided by 33,778,875. Draw a permutation $(i,j,k)$ of the three parties uniformly and independently of the inputs. The isolated party $i$ returns the corresponding digit of the first column for input 0 or 1. The block $(j,k)$ reads its digit at inputs $00,01,10,11$ in that order and decodes it as $2a_j+a_k$. This rule is deterministic conditional on the row and permutation, so it factors across the indicated cut.

    isolated   pair   weight
       00      0212      27648
       00      3212     215744
       01      3003      27648
       10      0213      36864
       10      2213      52352
       10      3222     480064
       10      3310     421824
       11      2310    1202432
       11      3120     424224
       11      3212    7885058
       11      3310     497200
       11      3332    5392274
       11      3333   17115543

For each of the 64 input-output choices, summing the weights of the matching row-permutation pairs and dividing by $6\cdot33778875$ yields the Born probability above. Run **python3 evidence/verify.py** to check every equality, the weights, all input normalizations, all observed two-party marginal constraints, and the witness value using integer and fraction arithmetic. The script needs only the standard library. The search used a floating-point LP to locate a support followed by exact rational reconstruction. No LP tolerance enters these checks.

## Consequence and scope

The inconsistency concerns how the catalogue describes earlier results. The experiment is a counterexample to the implication that a positive value of the cited witness excludes the model in PC-282. It says nothing about whether **other** tests on this state could do so. The record should keep the original question and label the relevant prior results by their within-block assumption. No theorem about the existence of a winning measurement for each state, checker defect, refutation of the pure-state conjecture or priority claim follows from this audit.
