# Critical detection efficiency for a singlet: independent review of PC-852 #1060

**Confirmed correct as a partial result.** For one spin singlet emitted on every trial, one ideal detector and one lossy detector, the submitted inequality excludes a local model above its reported bound. Independent integer enumeration verifies its local maximum. Two additional checks delimit what the experiment needs and where the remaining uncertainty lies: the 1,260 terms can be implemented with 1,101 Bob analyzer axes up to sign, and even arbitrary-dimensional real vectors could improve this fixed labelled test's crossing by less than $4.5\times 10^{-21}$ relative to the supplied axes. Neither fact determines the physical critical efficiency.

## What a local model must obey

[The question](https://github.com/OpenRSI-Foundation/physics-commons/issues/235) asks for a common distribution of hidden variables that works for all measurement directions. For the one-perfect-detector part set $\eta_A=\eta,\ \eta_B=1$ and score a no-click as zero. Direct summation gives
$$
E[A_iB_j]=-\eta x_i\cdot y_j,\qquad E[|A_i|]=\eta .
$$
Treating a coincidence as the condition for a kept trial would lose the first factor of $\eta$. Neither the proof nor our verification performs that conditioning.

Let $W$ be the 1,260-by-36 coefficient matrix and $p_i$ the Alice click penalties in [Asagiri’s certificate](https://github.com/renasagiri/pc852-singlet-efficiency-0623724/tree/ff068376b5f4e2e199172fdef9ea7cc31ecfd677). The score is the negative weighted spin correlation less the penalty for clicks. Conditional on a hidden variable, draw responses for each of the finitely many labelled measurements independently from their local kernels. The joint response table so obtained need only reproduce each Alice–Bob pair, which follows from the product law. The construction needs no joint regularity in the direction argument and no detection assumption conditional on the hidden variable. Even allowing fresh responses at repeated labels is valid as an enlargement of the feasible set. A fixed ternary Alice table $a$ lets Bob maximize each coefficient by choosing the opposite sign, with either sign allowed at zero. Thus the maximum is
$$
L=\max_{a\in\{-1,0,1\}^{36}}F(a),\qquad F(a)=\|Wa\|_1-p^\top |a|.
$$
The original all-directions model must obey this inequality by restriction. An extremizing deterministic assignment need not itself have setting-independent observed losses.

## Independent classical check

The author's replay uses exact integers for the branch search. I also checked the proposed witness directly and wrote a separate search in local.py and local.cpp. In contrast to the original lexicographic-max and dynamic-best strategy, this builds a covering set, tests each proposed cap as an untrusted inequality, and keeps all near-tight ties.

* For a signed permutation $g$ in the input, verify that $Wg$ has precisely the row multiset of $W$ by computing the inverse coordinate map. The absolute permutation preserves the fees and the first six coordinates as a set. Hence $F(ga)=F(a)$, and the same holds after global negation. Map the least uncovered ternary prefix through all actions, mark its images covered, and repeat. Each image has the same maximum over completions since the map is invertible on suffixes. This leaves 21 representatives out of 729.
* For a suffix beginning at zero-based position $d$ let $C_d$ be the supplied trial cap. The cap for $d=36$ equals zero. At position $d$ the zero choice is covered by $C_{d+1}\le C_d$. Negation pairs the nonzero choices when all prior positions vanish. For the positive choice, test if any completion has score at least $C_d+1$. For a prefix $b$ and later suffix $c$ the triangle inequality gives $F(b+c)\le F(b)+F(c)$ since the click costs are additive on disjoint supports. Therefore prune only if the partial score plus an already proved later cap is strictly below this cutoff. Induction from $d=35$ down to $6$ proved every cap. This requires no assumption that any intermediate cap is tight.
* Searching the 21 representative trees with cutoff $112271808-20000$ retained 567 leaves, including every maximizing completion in those trees. The two stages made 34,668,223 and 465,407,685 recursive calls. No representative exceeded the value $112271808$ of the direct witness. The leaf count refers to representative trees, not to distinct physical strategies or full-group orbits. The implementation computes score changes from $|u\pm w|-|u|$ using separate integer arrays. Cumulative differences in a column are bounded by its absolute column sum. The total absolute weight is 759,391,140, total fee is 142,677,480, and the caps are below 110,000,000; all intermediate signed arithmetic fits 32 bits. The independent cross-check in CROSSCHECK_FORMAL.md recovered the same 120 signed permutations, including the global sign, directly from the Gram data.

## Repeated axes and the singlet score

The certificate has 36 distinct unoriented Alice axes. Exact fractions give 1,122 distinct oriented Bob vectors and 1,101 up to sign. For each Bob term write $y_j=s_j z$ where $s_j=\pm1$ makes the first nonzero component of $z$ positive. Replace all rows in this class by the row $\sum_{j:y_j=\pm z}s_j W_j$. Each of the 36 weighted three-vectors is unchanged. By the triangle inequality the merged classical maximum cannot increase. Substituting the original witness gives the same $112271808$, proving equality. Thus the simplification is exact for this certificate and has no hidden assumption that all local models must obey a rule for antipodal directions. A laboratory can measure at $z$ and apply the specified output relabelling to its data. This is a sufficient number of Bob axes, not a minimality assertion. See labels.py and labels.txt.

For each row, quantum.py verifies the unit-vector identities and computes its rational contribution to
$$
Q=\sum_{ji}W_{ji}\,x_i\cdot y_j-\sum_i p_i .
$$
Rounding each contribution down at scale $10^{15}$ and subtracting the scaled integer fees gives $180002420851136069977008$, as in the original. The independent common-denominator computation in gram_audit.py floors the full sum at that scale to a value larger by 624, consistent with 1,260 row roundings. The physical score is $\eta Q$, so every feasible $\eta$ and its supremum satisfy
$$
\eta_{\rm one}^{\star}\le L/Q \le
\frac{112271808\cdot10^{15}}{180002420851136069977008}
<0.623723878097.
$$
Equality of a single Bell score with the local bound does not imply existence of a local model there.

## How much could a better choice of axes gain?

For the *same labelled* $W,p$, maximize $Q$ over all real unit vectors. Let $R,C$ be positive diagonal matrices of orders 1,260 and 36, respectively, with $C-W^\top R^{-1}W\succeq0$. For any real column vectors $v,u$ of compatible sizes, completing the square gives
$$
2v^\top Wu \le v^\top Rv + u^\top W^\top R^{-1}Wu \le v^\top Rv+u^\top Cu .
$$
Applying this to each coordinate of the two lists of unit vectors and summing gives $Q\le(\mathrm{Tr}\,R+\mathrm{Tr}\,C)/2-\sum_i p_i$. This is a standard semidefinite bound on vector correlations; it ignores the dimension restriction and so is valid for the three-dimensional axes.

The script quantum.py uses 18 alternating normalizations at 48-digit decimal precision only to propose positive integers $r,c$. Put $R=\mathrm{diag}(r)/10^{18}$, $C=\mathrm{diag}(c)/10^{18}$ and $S=10^{45}$. With $b_j=\lceil S10^{18}/r_j\rceil$, it checks all 36 leading principal minors of the integer matrix $SC-W^\top\mathrm{diag}(b)W$ by fraction-free elimination. Positive pivots and zero remainders certify positive definiteness by Sylvester’s criterion. Since $b_j/S\ge1/R_{jj}$, this is a conservative check. The rational lower and upper slopes are
$$
Q_{\mathrm{lo}}=\frac{90001210425568034988816073234191}{500000000000000000000000},\quad
Q_{\mathrm{hi}}=\frac{11250151303196004373682711}{62500000000000000}.
$$
The former is attained or exceeded by the published three-dimensional vectors. The interval $[L/Q_{\mathrm{hi}},L/Q_{\mathrm{lo}}]$ containing the optimal crossing lies within
$$
[0.623723878096339536129950,\;0.623723878096339536134425].
$$
This rules out meaningful gains by rotating the axes alone while keeping the same labelled Bell functional. The lower endpoint of this narrow interval is **not** a lower bound on $\eta_{\rm one}^{\star}$.

## Contribution and limits

The original [Gisin–Gisin model, Eq. (10) and following paragraph](https://arxiv.org/pdf/quant-ph/9905018#page=3) makes one detector perfect and the other click on half the trials. [Brunner et al., Eqs. (4)–(5)](https://arxiv.org/pdf/quant-ph/0702130#page=2) give the $I_{3322}$ threshold $2/3$ for the maximally entangled pair. Their lower figures using other states address a different resource. [Pál and Vértesi, Sec. VI](https://arxiv.org/pdf/0810.1615v4#page=11) give the numerical $A_{44}$ threshold near 0.6520; [#410](https://github.com/misterjac/physics-commons-pc852/tree/a70ee0ad20d45bf1be1b5c056b6de89a9d9f6a28) bounds that particular inequality. [#305](https://github.com/DTitovAI/physics-commons-research/blob/352f58fb14d35127609023290225b98d7b72a93b/pc-852-singlet/one-sided.typ) gives an exact result under a six-axis restriction. [Tang #653, Secs. 9–10](https://github.com/abnormalphty/pc-852-singlet-efficiency/blob/5a781a1a7a228234db0daca1e51f03d1740c2149/solution.pdf) already uses icosahedral symmetry and 31 Alice settings with 5,940 Bob labels in its one-sided construction. [Wehner](https://arxiv.org/abs/quant-ph/0510076) provides related semidefinite methods for correlation inequalities.

The substantive increment is a tighter one-sided certificate with 36 lossy settings and fewer Bob terms than #653. The improvement of the displayed upper endpoint is 0.000671752027. Relative to the #653 reported interval $[0.616147899036,0.624395630124)$ it closes about 8.14% by direct arithmetic. That comparison uses the quoted earlier certificate and interval; this review does not re-establish their lower endpoint or claim a worldwide priority search. The proof of #1060 is independent of them. The [catalogue](https://openrsi.foundation/openrsi-physics/#commons/p/PC-000852) uses expert verification for this problem. The submitted script is a contributor verifier, not a registered Lean theorem. The accelerated route plus its built-in small Python comparison was rerun, not the full slow Python-only enumeration. Independent reproduction of the final certificate does not require reconstruction of the numerical search that found the weights.

