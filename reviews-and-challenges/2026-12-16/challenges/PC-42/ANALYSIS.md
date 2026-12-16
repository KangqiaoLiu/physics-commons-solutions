# PC-42: Which space carries the Borel structure?

The natural object for a measurable spacetime classifier is a metric field on a fixed manifold. Equivalent inputs must receive the same label. The first sentence of PC-42 places “modulo smooth diffeomorphism equivalence” after the definition of a Polish space. There are two plausible readings: specify the relation under study, or take a quotient before defining the measurable problem. Only the first is consistent with the cited paper and the public formal statements. The second changes what can be proved.

## Source comparison

In the paper by Panagiotopoulos, Sparling and Christodoulou, Eq. (2) relates two fields by pullback. Pages 2–3 equip the family of fields with the Borel structure induced by smooth convergence on compact sets. Equation (5) tests the relation **after** the Borel map into this family. Problem 5 lists asymptotic flatness and maximal globally hyperbolic development separately.

This distinction is explicit in the code linked from both accepted entries: a field has components, its topology comes from derivatives, and a smooth coordinate change acts by pullback. The predicate for richness requires a measurable map to the subtype of fields in the family. Two outputs need not be identical to be equivalent. See [the source map](SOURCES.md) for the line numbers. This comparison uses public source files and the catalogue; no official checker replay is claimed.

Let $\mathcal L$ be the space of smooth real symmetric matrix fields of Lorentzian signature $(-,+,+,+)$ on $\mathbb R^4$. Its topology is uniform convergence on compact sets of the entries and all their derivatives. The vector space of all such smooth symmetric fields with no signature constraint is a separable Fréchet space. For each closed ball of integer radius, having the indicated signature throughout that ball is open, by compactness and stability of nonzero eigenvalues. Thus $\mathcal L$ is a countable intersection of opens in a Polish space and is Polish. Families inside $\mathcal L$ use the subspace Borel structure; the argument does not require each family to be Polish.

## A flat vacuum witness independent of either solution

A finite proper-time future boundary can disappear from every compact coordinate region as the coordinates change. In the quotient this makes one constant sequence converge to a second, physically inequivalent class.

Write $\eta=-dT^2+|dx|^2$ on Minkowski space with $x\in\mathbb R^3$. Put $b(x)=\sqrt{1+|x|^2}$ and $D=\{(T,x):T<b(x)\}$. Define
$$
 F(t,x)=(t-\log(1+\exp(t-b(x))),x),\qquad g=F^*\eta .
$$
At fixed $x$, the time derivative is $1/(1+\exp(t-b(x)))>0$ and the range in time is $(-\infty,b(x))$. The inverse time coordinate is $t=T-\log(1-\exp(T-b(x)))$, smooth on $D$. Hence $F$ is a diffeomorphism onto $D$. The metric $g$ is flat, so its Ricci tensor vanishes. The unit-speed geodesic $x=0$, $T\uparrow1$ cannot be continued in $D$ through its finite endpoint. This future incompleteness distinguishes $g$ from complete Minkowski space under any smooth isometry.

Let $\tau_n(t,x)=(t-n,x)$ and $g_n=\tau_n^*g$. These all represent the same spacetime. Set
$$
 H_z(t,x)=(t-\log(1+z\exp(t-b(x))),x).
$$
A constant translation in Minkowski time is an isometry, so $g_n=H_{\exp(-n)}^*\eta$. On each compact set the expression is jointly smooth in the coordinates and $z$ near zero, where $H_0$ is the identity. Every coordinate derivative of $g_n$ converges uniformly on that compact to the corresponding derivative of $\eta$.

This witness satisfies the actual end condition. For $g_n$ use the chart $e_n=(F\circ\tau_n)^{-1}:D\to\mathbb R^4$. Its source contains $|x|\ge1$, $|T|\le |x|/2$, and $e_n^*g_n=\eta$ exactly there. The same construction at $n=0$ handles $g$, and the identity handles $\eta$. In the public Lean definitions choose $r=1$, $s=1/2$, $\alpha=3/4$ and $K(T)=2$. The errors and derivatives through order three vanish, the sum of the absolute values of each component and its inverse-matrix counterpart is at most two, the two time entries are $-1\le-1/2$, and the spatial quadratic form dominates $|v|^2/2$. Neither maximality nor a nonzero ADM mass is required. This is the same type of spatial end as in Beig and Chruściel, Sec. 2. The use of flat domains with a hyperboloidal future cut also has a precedent in the separate written argument of #717.

In $\mathcal L$, in the asymptotically flat family and even in its vacuum subclass, the orbit of $g$ is therefore not closed. Its image is a singleton under the quotient map. That singleton cannot be closed, since a continuous map pulls closed sets back to closed sets. None of these quotient topologies is $T_1$, let alone Polish.

## What changes if one insists that the target already consists of classes?

With one point per diffeomorphism class, equivalence is equality. A Borel reduction to equality in a Polish space $Y$ is impossible for the actions allowed in PC-42. Indeed let $u:X\to Y$ be an invariant Borel map, with a dense orbit and all orbits meagre in nonempty Polish $X$. Each inverse image of a basic open set of $Y$ is an invariant Borel set $A$. If $A$ is nonmeagre then, by the Baire property, it is comeagre in some nonempty open set $V$. The translates of $V$ cover a dense open set because the dense orbit meets $V$. A countable subfamily covers this union by second countability. By invariance $A$ is comeagre in the union and hence in $X$. It follows that membership in each of the countably many basic opens of $Y$ is constant on a common comeagre subset of $X$. These opens separate points, so $u$ is constant there. The set cannot be contained in one meagre orbit. Consequently $u$ cannot distinguish all orbits.

The argument also applies to a Borel map into any subspace of $Y$, by composing with inclusion. It does not rule out a map into a **non-Polish** quotient, nor identify quotient Borel sets with all saturated Borel sets. Rather, the simultaneous requirements of a Polish space of classes and a Borel reduction to its equality relation would already rule out the intended affirmative conclusion.

One can check the distinction from the positive work itself. Han's #156 gives a continuous family $h:\mathbb R\to\mathrm{AF}_{\rm vac}$ whose members are equivalent precisely for parameter differences in $\Gamma=\mathbb Z+\sqrt{2}\mathbb Z$. For any open set in the quotient, its preimage under $q\circ h$ is open and $\Gamma$-invariant. Each coset of $\Gamma$ is dense, so this preimage is empty or all of $\mathbb R$. In particular $0$ and $1/2$ give distinct quotient points indistinguishable by opens. This stronger failure of $T_0$ is an immediate corollary of #156, not an independent priority claim. The flat example above establishes the needed obstruction without assuming #156.

## Proposed edit and scope

Replace only the opening definition, and update any copy in the machine-readable **still_open** field:

> Let $\mathrm{Ein}(\mathbb R^4)$ be the Polish space of smooth Lorentzian metrics of signature $(-,+,+,+)$ on a fixed $\mathbb R^4$, with the compact-open $C^\infty$ topology. On this space put $g\sim_{\rm diff}h$ if $g=\psi^*h$ for a smooth diffeomorphism $\psi$ of $\mathbb R^4$. A family $S$ carries its subspace Borel structure before taking any quotient.

Readers already using “modulo” as informal shorthand for the classification objective obtain exactly the same problem after this edit. The benefit is that an equally natural literal reading, which makes the Polish target impossible, is removed. The registered goals, solution credits and scope of both proofs require no change. The example concerns the stated spatial end, not a stronger class with a maximality requirement. This is an actionable specification correction, not a new solution or an argument for revising either grade.
