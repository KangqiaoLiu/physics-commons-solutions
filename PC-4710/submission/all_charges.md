# A common periodic point gap in all charge sectors

## 1. Reference and periodic extension

The stacking and surface constructions admit a common periodic reference at each size for all total charges. The models retain their chosen finite-density sectors, on which the arguments in the two proofs are unchanged.

Write $\widehat N$ for the physical number operator, $N_0$ for the selected charge and $E_L$ for the original reference on that sector. For a constant real $\Lambda$, define a new family and a new reference at the outset by

$$
H'_L(s,\theta)=H_L(s,\theta)+i\Lambda\widehat N,\qquad
E'_L=E_L+i\Lambda N_0 .
$$

All total charges at the given size use this same $E'_L$. The initial free Bloch operator is shifted by $i\Lambda I$ and is evaluated at its fixed point $i\Lambda$. The Bloch windings are unchanged. The term added to $H$ is a bounded onsite term per orbital, independent of twists, size and path parameter, and conserves particle number. Its use is permitted for number-conserving non-Hermitian Hamiltonians without further symmetry or sign restrictions. One could take either sign with the estimates below. In a stack of $m$ layers the term is $i\Lambda$ times the **total** number, and the reference is $mE'_L$. Both prescriptions are additive under the physical sum. The scalar reference never changes with a deformation or twist.

This is a new choice of endpoints and path, not a proposal to move the reference along a path or to connect the old and new systems at a fixed old reference. In particular the initial Bloch winding of $H'$ is asserted at $i\Lambda$, not at the unshifted origin. At the distinguished charge the entire shifted matrix agrees with the old shifted matrix. Our task is to check every other charge without using a correction of order the volume in the coupling strength.

## 2. Exact half filling and physical doubling

Use the four-orbital profiles, notation and bounds from [the stacking construction](stacking.md). Put $\Lambda=1$, $N_0=2V$ for a single layer and $E'_L=-2V\alpha+1/K+2Vi$. For $1\le m\le K$ and charge $Q$, let $j$ count holes in the $2mV$ atomic orbitals, and let $q$ count mobile particles in both mobile orbitals across all layers. Here $q$ denotes a count, in contrast to the trigonometric polynomial $q(x)$ in the stacking construction. The charge deviation is $Q-2mV=q-j$. These blocks are invariant for the endpoints and for the interpolations, including the nonnegative onsite interaction in the stacking construction.

Write $F'=H'^{(m)}_L-mE'_L I$ on such a block and use $\operatorname{Re}F'=(F'+F'^\dagger)/2$, $\operatorname{Im}F'=(F'-F'^\dagger)/(2i)$. The mobile one-body Hermitian part is bounded below by $-5\delta-\beta$, and the norm of its imaginary part is at most $\sqrt{3}\delta+\beta\le 2\delta+\beta$. These bounds lift to $q$ times the one-body bounds by restricting the sum on a tensor power to its exterior power. The optional interaction is Hermitian and nonnegative. Thus

$$
\operatorname{Re}F'\ \ge\ [j(1-6\delta)-(5\delta+\beta)q-m/K]I,\qquad
\|\operatorname{Im}F'-(q-j)I\|\le (2\delta+\beta)q.
$$

A definite Hermitian or imaginary part bounded away from zero by $c$ bounds the minimum singular value below by $c$, by applying Cauchy–Schwarz to the expectation in any unit vector.

Suppose $q\ne j$. Since $0<\delta\le 1/100$, $\beta=\delta^2/128$, there are three exhaustive cases.

1. If $q>2j$, the imaginary part is positive with lower bound $(1/2-2\delta-\beta)q>0.47q$.
2. If $q\le 2j$ and $j\le 2$, the sign of the imaginary part is that of $q-j$ and its absolute margin is at least $1-4(2\delta+\beta)>0.9$.
3. If $q\le 2j$ and $j\ge 3$, the real part is bounded below by $3(1-16\delta-2\beta)-2>0.5$.

The estimates hold already at the worst endpoint $\delta=1/100$, as verified with rational arithmetic in [charges.py](../code/charges.py). In the remaining blocks $q=j$, the shifted operator agrees exactly with that in the stacking construction. Consequently the closed disk of radius $\delta^2/64$ is excluded at **all charges simultaneously**, over all twists, sizes and admissible paths constructed for the physical stack. Each off-target block can also be contracted within invertible matrices using its definite part, so its cubic winding is zero. This last contraction is only a calculation of an integer.

In particular the following comparisons now use a common periodic gap for every charge.

- For $K=1$ the selected many-body integer is $2V p_1$. Any two nonzero initial free integers are connected through the specified local, generally interacting path for common $p_1$. Different $p_1$ obstruct connectivity even at common initial free winding. Combining these examples for arbitrary $R$ rules out a path invariant equal to any nonconstant function of the initial free integer on this domain.
- For $K=2$, $R=1$, compare the labels $(n,p_2,p_3)=(1,1,0)$ and $(1,0,0)$. The single layers are connected even with the Bloch gap held open. Both identical doubles have a common all-charge gap, but at total charge $4V$ their windings are $8V$ and zero. A gapped double cannot be assigned a unique class from the single-layer class.

The reference used to measure the one-body topology and the common reference used in all the many-body sectors are different physical data. A rule such as $E_L=N_0\varepsilon$ with $\varepsilon$ the one-body reference would impose a further relation and is not used here.

## 3. Surface family

Apply Section 1 with $\Lambda=100$, $N_0=2V+1$, $E'_L=-40V+100i(2V+1)$ to the model of the [surface proof](surface.md). This choice is independent of the integer $n$. On the **torus** let $j$ be the number of holes in the $f$ doublet and $q$ the total number of particles outside $f$, including atomic $b$ particles. In a periodic block the charge deviation is $q-j-1$. Write $F'=H'_L-E'_L I-EI$ with $|E|\le\rho=1/4$. Let $B=5.02$ and $\Gamma=20$ as in that proof. The imaginary part of one mobile particle has norm at most $B$; the remote shifts have imaginary norm at most 1, regardless of the real onsite energies. The commuting periodic loss counts occupied tags with multiplicity at most the number $j+q$ of holes and particles. Therefore for the whole interpolation,

$$
\operatorname{Re}F'\ge [20j-Bq-\rho]I,\qquad
\|\operatorname{Im}F'-100(q-j-1)I\|\le Bq+20(j+q)+\rho.
$$

For $q\ne j+1$ and $j\ge1,\ q\le3j$, the real margin exceeds $4j$. For $q>3j$ and $q\ne j+1$, the integer inequality $q-j-1\ge q/2$ holds: at $j=0$ one has $q\ge2$, and at $j\ge1$ one has $q\ge3j+1\ge2j+2$. The imaginary margin is then at least

$$
[50-B-80/3-\rho]q>17q.
$$

The remaining off-target block $q=j=0$ has margin at least $100-\rho>99$. For $q=j+1$ the surface proof gives a periodic margin of at least $0.73$. This verifies the full periodic assertion, including the initial free endpoint.

To interpret the half-cylinder limit, subtract the energy of the reference sea including its imaginary shift. On finite-excitation configurations let $\widehat Q$ be the number of particles outside $f$ minus the number of $f$ holes. The new relative operator at the prescribed reference is the old one plus $100i(\widehat Q-1)$. The difference vanishes on the whole sector $\widehat Q=1$, including states with a fluctuating number of matched surface pairs. Equality on the common core gives equality of the closed operators there. Charge-preserving perturbations satisfying the hypotheses of the surface proof have the same effect on this sector as before. Thus its right or adjoint eigenbundle, exponential localization, finite-section Fredholm statement and stability bounds are unchanged. Only the periodic assertion has been enlarged to all charges; no half-space assertion is made for other charges.
