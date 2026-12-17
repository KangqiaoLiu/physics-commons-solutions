# PC-2559: independent check of the fixed-wall route and sharp scale for relative source recovery

2026-12-17. Companion to the fixed-wall odd-limit and spatial-parity notes. For the unmodified positive-λ resolvent in the actual embedded canonical law, the relative ordinary L² source residual goes to zero **if and only if λL² tends to zero**. More precisely, its component along the source divided by the source amplitude is comparable to λL²/(1+λL²). No wall regularity, spatial graph recovery, or equality of conductivities follows.

## Generator and measure

Let I={2,…,L−1}, w=(q₁,q_L), r_i=q_{i+1}−q_i, V(r)=r²/2+r⁴/4, s,k,γ>0 fixed. The finite Hamiltonian at fixed walls is
    H_w=Σ_{i∈I}(p_i²+kq_i²)/2+Σ_{i=1}^{L−1}V(r_i).
Use the conditional law μ_w proportional to exp(−H_w/s) in the interior and integrate w against its actual two-site marginal in the stationary full-line Gibbs law ν_s. All ordinary norms below use this joint marginal, not an arbitrary deterministic choice of w, and not the spatial covariance quotient. The Hamiltonian and positive flip operators are
    A=Σ_{i∈I} A_i,  A_i=p_i ∂_{q_i}+[V′(r_i)−V′(r_{i−1})−k q_i]∂_{p_i},
    B=γΣ_{i∈I}(I−R_i).
H_w is coercive in interior variables, so the complete Hamiltonian flow preserves each μ_w and its joint mixture. Take the skew-adjoint generator of this unitary flow. Interior total reversal preserves its domain and conjugates A to −A. The projection Π averages all interior sign flips; Q=I−Π. No application of A to Π of a domain vector is needed. B acts by 2γ times the size of a momentum sign set. In particular B≥2γ on odd vectors. Moment estimates for the embedded finite block are uniform in L after averaging w.

For clarity, the latter moment assertion does not require bounds uniform in arbitrarily large deterministic wall values. In the pinned Gibbs law the symmetric transfer kernel is K(x,y)=exp(−[V(y−x)+k(x²+y²)/4]/s). Its strictly positive Hilbert–Schmidt kernel has a positive normalized top eigenfunction h and leading eigenvalue b>0. The one-site marginal is h(x)² dx. Indeed the Markov transition K(x,y)h(y)/(b h(x)) has this invariant law and the required Gibbs bridges. Equivalently, conditioning a stationary Gibbs law on endpoints x,y at distances n gives the middle-site density Kⁿ(x,z)Kⁿ(z,y)/K^{2n}(x,y). The compact positive operator spectral gap gives b^{−n}Kⁿ(x,·)→h(x)h(·) in L² uniformly for x on compact sets, by acting n−1 times on K(x,·). Since h is continuous and positive, the middle-site density tends in L¹ to h² uniformly for endpoints in compact sets; stationary endpoint marginals are tight, so this identifies the marginal without any prior moment assumption. By the eigenfunction equation and Cauchy–Schwarz,
    h(x) ≤ b^{−1} exp(−kx²/(4s)) (∫ exp(−ky²/(2s)) dy)^{1/2}.
Thus all position moments are finite, including moments of local forces and products by Hölder. The momenta are independent N(0,s), also independent of positions.

## Precise scale and proof

Take real η on I with Ση_i=0, ||η||_{ℓ²}≤C L^{−1/2}, and |M|=|−Σiη_i|≥mL for some m>0 independent of L. This includes the separated macroscopic signed ramps. Define
    g=Ση_i p_i²,   u=(λ+B−A)⁻¹(−g),   o=odd part of u,   R=g−ΠAo,
    δ=||R||/||g||,   ρ=⟨g,R⟩/||g||²,   t=λL².
Then ||g||²=2s²||η||²_{ℓ²}≍L^{−1}; the lower bound follows by |M|≤(Σ i²)^{1/2}||η||_{ℓ²}. There are constants independent of L and λ>0 such that
    c t/(1+t) ≤ ρ ≤ C t/(1+t),    ρ ≤ δ ≤ √ρ ≤ 1.
The lower and upper constants may depend on k,s,γ and the profile bounds. No precise small-t exponent for δ itself is claimed.

**Low-frequency energy test.** Assign the rightmost wall bond to the last interior site:
    E_i=(p_i²+kq_i²)/2+V(r_{i−1})+1_{i=L−1}V(r_{L−1}).
With j_i=−p_i V′(r_i) for 2≤i≤L−2 and j₁=j_{L−1}=0, one has AE_i=j_{i−1}−j_i, including the boundary indices. This convention makes the test valid even without a macroscopic separation of ramp supports. Put a_i=−i/L², G=Σa_i E_i, F=G−μ_w(G). The conditional mean is a function only of w and lies in the kernel of the flow generator. Thus F∈D(A), ΠF=F, and AF=Σ_{i=2}^{L−2}(a_{i+1}−a_i)j_i. The polynomials are in the generator domain by the flow integral identity and finite moments. Distinct currents are orthogonal by independent momentum signs, whence ||AF||²≤C L^{−3}. Since μ_w(g)=0 and Var(p_i²)=2s²,
    ⟨F,g⟩=s²Σ a_iη_i=s² M/L²,   |⟨F,g⟩|≥s²m/L.
Using instead a smooth opposite-plateau ramp test as in the earlier note gives 2s²/L when those plateaus exist; its calculation is correct.

The conditional Hessian of H_w/s is at least min(1,k)/s times the identity because V″≥1. Apply Brascamp–Lieb's variance inequality on each fiber and then integrate w:
    ||F||²=E_w Var_{μ_w}(G) ≤ [s/min(1,k)] E ||∇_{int}G||² ≤ C/L.
Indeed ∂_{p_i}G=a_i p_i and ∂_{q_i}G=a_i[kq_i+V′(r_{i−1})]−a_{i+1}V′(r_i) with the convention a_L=a_{L−1}. The uniform joint moment bounds above yield the final estimate. Conditional rather than global centering avoids any additional estimate on correlations of wall coordinates. Reference for the exact inequality: Carlen, Cordero-Erausquin and Lieb, Ann. Inst. H. Poincaré Probab. Statist. 49 (2013), Eq. (1.3), https://www.numdam.org/item/10.1214/11-AIHP462.pdf#page=2 .

**Resolvent lower bound.** The projected equation gives R=−λΠu. Testing the full equation with u and multiplying by λ yields
    ⟨g,R⟩=λ²||u||²+λ⟨u,Bu⟩ ≥ ||R||²+2γλ||o||².
In particular δ²≤ρ≤δ≤1. Next,
    ⟨F,g⟩=⟨F,R⟩−⟨AF,o⟩,
    |⟨F,g⟩|² ≤ (||F||²+||AF||²/(2γλ)) ⟨g,R⟩.
Dividing by ||g||² and using the energy-test estimates gives ρ≥c t/(1+t). Also |⟨F,ΠAo⟩|/|⟨F,g⟩|≤C/√t, so for t→∞ this particular channel of the required source is lost. The latter is not a claim that all source components vanish.

**Matching upper bound for ρ.** For odd φ∈D(A) let
    J_λ(φ)=||(λ+B)^{1/2}φ||²+||(λ+B)^{−1/2}(Aφ−g)||².
The odd/even resolvent equations imply both minimization by o and λJ_λ(o)=⟨g,R⟩: the even part e satisfies Ao−g=(λ+B)e, Ae=(λ+B)o; the first variation vanishes by skew-adjointness. For each interior pair (i,i+1), write f_i=p_i p_{i+1}/V″(r_i), ψ_i=(A_{i+1}−A_i)f_i. The sign projection selects [A_i,A_{i+1}] f_i=(p_i²−p_{i+1}²). Put c_i=Σ_{j=2}^i η_j, ψ=Σ_{i=2}^{L−2}c_i ψ_i. Then ΠAψ=g and |c_i|≤√L||η||_{ℓ²}≤C. Each ψ_i has a single odd sign at i or i+1, hence Bψ_i=2γψ_i. Each QAψ_i has nonempty sign sets in {i−1,i,i+1,i+2}∩I. Consequently disjoint sign windows are L² orthogonal within each family, independently of any positional correlations. The individual norms are bounded uniformly by the joint moments above, since V″ has no zeros and each term involves a fixed number of variables. Thus ||ψ||²+||QAψ||²≤CL and for λ≤1,
    J_λ(o)≤J_λ(ψ)≤(1+2γ)||ψ||²+(2γ)^{−1}||QAψ||²≤CL.
It follows that ρ≤C λL², which together with ρ≤1 also gives the stated upper bound at all λ. This proves the iff statement on the scale λL².

## Full-line wall parity and limitations

For a total-odd local trial φ depending on block positions and only interior momenta, with its wall derivatives in ordinary joint L², W₁=p₁∂_{q₁}φ has sign sets of minimum 1 and size at least two; W_L=p_L∂_{q_L}φ has sign sets of maximum L and size at least two. Each separately is orthogonal to every nontrivial translate, also after B_full^{−1/2}. Thus each squared spatial norm equals its ordinary squared norm, bounded by s/(4γ) times the squared derivative norm after B_full^{−1/2}. Cross terms between the two wall pieces or with the bulk need not vanish. The buffered commutator trial has zero wall derivatives and its normalization by M=Σ c_i retains precisely the one-bond translate class; increasing the block alone does not improve that spatial cost. The relative-source threshold does not give derivative bounds on the optimizing odd limit, control the full spatial graph, preclude a modified correction, or imply D₋=D.
