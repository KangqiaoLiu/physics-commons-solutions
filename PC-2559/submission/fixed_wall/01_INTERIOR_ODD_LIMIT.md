# PC-2559: rigorous constrained interior odd limit for the fixed-wall trial

2026-12-17. Independent audit companion to Neon's `FIXED_WALL_BULK_LOWER_BOUND.md`. Result: a fixed finite block has a strong odd graph limit, with convergence of the interior variational cost. Fixed-wall graph regularity does not cover derivatives of wall positions, and these are required for the full-line spatial covariance graph. In particular this is not a proof of D₋(s)=D(s).

## Hilbert spaces and domains

Freeze the two endpoint positions w=(q₁,q_L) and retain interior sites 2,…,L−1. Let A=A_int be the interior Hamiltonian generator and B=γ∑(I−R_j), with flips only in those interior sites. For fixed w the deterministic Hamiltonian flow is globally defined: each orbit has conserved energy, and harmonic pinning plus the nonnegative quartic bonds bound every interior p and q on finite energy sets. The flow preserves the conditional canonical measure μ_{s,w}, so composition with the flow gives a strongly continuous unitary group on H=L²(μ_{s,w}). Strong continuity follows first on bounded continuous functions by dominated convergence and then by density. A is its closed skew-adjoint generator. The same argument works on a fixed noncritical microcanonical shell: use Liouville invariance restricted by energy. There is no infinite-dimensional mixing or gap assumption here.

Equivalently use the joint Hilbert space H=L²(ρ_s(dw) μ_{s,w}), where ρ_s is the marginal of (q₁,q_L) in the full-line Gibbs measure and μ_{s,w} is exactly its interior conditional law by the nearest-neighbor Gibbs specification; momenta outside the interior are dropped in this embedding. The fiberwise flow leaves w unchanged and preserves this law, giving the same closed A on H. All fixed local polynomial moments are available in this joint canonical space. It is this embedded finite-block measure, not a periodic or free-ended comparison measure, that is used for the interior calculation.

B is bounded, self-adjoint and nonnegative, with eigenvalues 2γ times the cardinality of the momentum parity set. Let Π project onto invariance under all interior sign flips, and Q=I−Π. B≥2γ on QH, BΠ=0. Total interior reversal J conjugates A→−A through the actual flow and preserves D(A); thus the even and odd total-parity projections preserve D(A), and A exchanges those parities. A single-coordinate sign flip and Π need **not** preserve D(A); no such property is used. The exact constraint below means Π(Aφ)=g for φ∈D(A), with the bounded Π applied to the output of the closed generator.

## Explicit feasible domain element

For arbitrary real η_j with ∑η_j=0, put g=∑_{j=2}^{L−1}η_j p_j². Set r=q_{i+1}−q_i and F_i=p_i p_{i+1}/V''(r) for each adjacent interior pair. Since V''(r)=1+3r²>0 and [A_i,A_{i+1}]=V''(r)(p_i∂_{p_{i+1}}−p_{i+1}∂_{p_i}),
   
    Π A(A_{i+1}F_i−A_iF_i) = [A_i,A_{i+1}]F_i = p_i²−p_{i+1}².

Indeed A_{i+1}F_i is odd at i only, A_iF_i is odd at i+1 only, and the all-sign projection selects exactly the matching A_i or A_{i+1} on the outside. Telescoping with c_i=∑_{j=2}^i η_j provides an explicit odd ψ with ΠAψ=g. It is smooth and polynomially bounded with polynomially bounded derivatives; the rational denominator V'' never vanishes. Both ψ and its formal A image are in the relevant H, so the exact flow integral identity ψ∘Φ_t−ψ=∫₀ᵗ(Aψ)∘Φ_v dv gives ψ∈D(A). On a shell this follows equally by compactness. This exact feasibility does not require shell mixing or the existence of an inverse on the mean-zero shell functions.

## Penalized minimization and limit

For λ>0 let u_λ=(λ+B−A)⁻¹(−g)∈D(A); the inverse exists by maximal dissipativity of A−B (bounded nonpositive perturbation of a skew-adjoint generator). Write u_λ=o_λ+e_λ in odd/even **total** parity. The equations are

    (λ+B)o_λ=Ae_λ,    (λ+B)e_λ=Ao_λ−g.

On the odd subspace of D(A) define

    J_λ(φ)=||(λ+B)^{1/2}φ||²+||(λ+B)^{-1/2}(Aφ−g)||².

The two equations and skew-adjointness give Euler–Lagrange: for odd h∈D(A), ⟨h,(λ+B)o_λ⟩+⟨Ah,e_λ⟩=0. Therefore o_λ uniquely minimizes J_λ (the squared norm of differences is strictly positive by the odd B gap). The output cost separates into λ⁻¹||ΠAφ−g||² and ||(λ+B)⁻¹ᐟ²QAφ||². Since the explicit ψ has ΠAψ=g, testing it yields sup_{0<λ≤1} J_λ(o_λ)<∞, at this fixed L. The first term bounds ||o_λ|| by the odd gap; the second bounds ||Ao_λ−g|| because B is bounded at this L. Thus A's closed linear graph is weakly closed and supplies weakly convergent graph subsequences. Along each weak subsequence the projected residual tends to zero strongly by ||ΠAo_λ−g||=O(√λ). The limiting odd φ_* belongs to D(A) and satisfies ΠAφ_*=g.

On Q, (λ+B)⁻¹ᐟ² converges in operator norm to B⁻¹ᐟ² by the Q gap. Thus weak lower semicontinuity and testing any feasible v give

    J₀(φ_*) ≤ liminf J_λ(o_λ) ≤ limsup J_λ(o_λ) ≤ J₀(v),
    J₀(v)=||B^{1/2}v||²+||B^{-1/2}QAv||²,    ΠAv=g.

Strict convexity makes the minimizer unique. The limits are for the whole λ sequence and the minimum costs converge to J₀(φ_*). In fact the Euler–Lagrange equation gives the exact squared-norm identity

    J_λ(φ_*)−J_λ(o_λ)
      =||(λ+B)^{1/2}(φ_*−o_λ)||²+||(λ+B)^{-1/2}A(φ_*−o_λ)||².

The left side tends to zero by the cost limits and exact feasibility of φ_*. On odd vectors the first term controls the L² norm, and the second controls the A image with a constant depending only on the fixed L. Thus o_λ→φ_* **strongly in D(A)** in either of the specified Hilbert spaces. This also gives Qe_λ→B⁻¹QAφ_*, but Πe_λ=λ⁻¹(ΠAo_λ−g) need not be bounded. No full even Poisson limit is asserted. The embedded version gives a jointly measurable odd interior corrector, with no wall-coordinate differentiability implication.

## What this does not prove

If M_η=−∑jη_j≠0, then φ_*/M_η has the desired interior exact constraint, a translation gradient of a linear kinetic observable b with μ_s(b)=s. Formally A_wall=p₁∂_{q₁}+p_L∂_{q_L}, so any suitably differentiable such trial has ΠA_wallφ=0. But the interior D(A) norm controls neither weak wall derivatives in L² nor their decay as L grows. Differentiating even the positive-λ equation in a wall position would require a source V''(r)∂_p u_λ and resolvent estimates not supplied here. The full-line norm also sums spatial translates, rather than merely being the ordinary L²(μ_s) cost above. A spatial average of translates of a fixed observable can have ordinary variance tending to zero while retaining exactly the original spatial covariance norm. To prove D₋(s)=D(s) via this family, still show full graph admissibility and a thermodynamic recovery of cost s²/D(s) for the normalization [j,φ]=s², including the wall penalty and any spatial cross terms.

Reflection does not algebraically cancel the wall norm. For example, adding the reflection-odd, simultaneous (q,p)-inversion-even trial δφ=q₁³p₂p₃p₄−q_L³p_{L−1}p_{L−2}p_{L−3}, L≥5, leaves ΠA_int unchanged (each summand is odd at three interior signs). Its wall leakage is equivalent modulo translations to 3(q_{L−3}²−q_L²)∏_{a=L−3}^L p_a. Distinct translates are orthogonal by momentum signs, so its B⁻¹ᐟ² spatial norm squared is 9s⁴ μ_s[(q_{L−3}²−q_L²)²]/(8γ)>0. This only rules out cancellation from those symmetries, not decay for the particular optimizing sequence.