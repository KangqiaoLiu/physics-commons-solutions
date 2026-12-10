# PC-3072: periodic common-kernel classification

Development contribution to the collaboration package, not a final solution. This gives an all-length proof of the required upper bound with one fewer word-sorting induction, plus a direct finite certificate for the local relations and a simpler integer virtual gauge for the explicit MPS. The proof below starts from the ten amplitude relations in Appendix E.1 of Moudgalya–Motrunich (https://arxiv.org/html/2209.03377v3#A5.SS1); the original periodic argument is in Appendix E.3. The change of cut in §1 and the one-step transport of the canonical representatives in §2 are the useful simplifications for this formalization.

## 0. Interfaces and conventions

Use the existing `PC3072WordReduction` definitions and all eight already proved lemmas. Let `f` be a complex amplitude function on length-L cyclic configurations at fixed labeled sites, with L even and L ≥ 4. It need not be invariant under translation. For every choice of cut, the linear word amplitude function is obtained by reading from that cut in the positive direction; extend it by zero on lists of lengths other than L. Denote by `f_j(w)` this function when the first letter of `w` is placed at site j (zero-based indices modulo L). The same local rules hold for every cut; all rules preserve length.

The relations used are

```
-- = 0                  -0 = -(0-)
00+ = +00               ++- = -++
++0 = -(0++)            0-+ = -+0
0+- = +-0               -+- = 2(0-0)
(+-) + (-+) + 2(00) = 0
2(0+0) + (++-) - (+-+) = 0
```

These are equalities of amplitudes with identical outside configurations, not identities between the basis kets. Each is imposed on any cyclic contiguous block. The coefficient 2 is essential. In addition to `Rules`, `ZeroRules`, `OneMinusRules`, the periodic proof needs the separate relation `00+ = +00`.

Use linearity: subtract two kernel vectors with the same selected representative amplitudes. It is enough to prove the resulting amplitude function is identically zero. No confluence of rewrites is needed, and no translational symmetry of the vector is assumed.

## 1. Eliminate the right-sorting problem by choosing the cut

For a word with a unique minus, choose the cut immediately after that minus. This is a change of coordinates of the *same* configuration, not an assertion of translation invariance. The word is now `u -`, where `u` has only plus and zero letters. More generally consider `u - 0^z`. If `u` has a zero, write it as `a 0 +^k`, taking the last zero in `u`. The existing theorem `one_minus_push_zero` moves this zero across `+^k -` to the right of the minus, preserving the condition of amplitude being zero. The new word is `a +^k - 0^(z+1)`. The number of zeros to the left of the minus decreases by one. Induction terminates at

    A(p,z) = +^p - 0^z,    p+z+1=L.

In fact p and z at termination are the original numbers of plus and zero letters. It is sufficient to know the amplitudes of A(p,z) at every cut. The proposed Lean file `PeriodicWordReduction.lean` specializes the existing verified left-sorting proof to an all-zero suffix. It is deliberately independent of the official definitions. Apply it to the cut at the unique minus with initial z=0.

For the official bridge, prove `Rules (f_j)`, `ZeroRules (f_j)`, `OneMinusRules (f_j)` for every j. Then apply the existing `determined_by_one_minus_and_single_zero` at a single fixed cut after the representative proof below. This covers all words, including any number of minus letters, not just the canonical family.

## 2. Periodic transport and elimination of the single-minus representatives

Write `A_j(p,z)=f_j(+^p - 0^z)`. The following paths are explicit, have lengths bounded linearly by L, and require only the local rules above. At any j, index the slots of the starting word by 0,...,L-1 relative to j; local moves can cross the seam. All indices in the following path descriptions are modulo L. The paths and their signs are implemented in `check_periodic_paths.py`.

### 2.1. p odd and z positive (hence z even)

At the end of the plus run, move `+-0` to `0+-`. Move the resulting zero leftward across (p−1)/2 pairs of plus letters using `++0 -> 0++`. The result is `0 +^p - 0^(z-1)`, which is exactly the representative at cut j+1. Thus

    A_j(p,z) = (-1)^((p-1)/2) A_{j+1}(p,z).

This one-step relation replaces the need to keep and subsequently merge two open-chain families. Iterating it shows that one amplitude at cut 0 determines all cuts. Its sign is consistent with the known tower momentum, but translation invariance was not assumed. For formalization, the first move starts at relative site p−1; the remaining moves start at p−3, p−5, ..., 0.

### 2.2. p even and z ≥ 2 (for even L, z is actually odd and ≥ 3)

At the minus, apply `-00 -> 0-0 -> -+-`. The first move contributes −1; the second contributes the factor 1/2 in the relation from the old to the new amplitude. Move the first minus left across the p/2 pairs of pluses. It reaches relative site 0. Move it left across the seam and across the z−2 remaining zeros until it is adjacent to the second minus. The final amplitude vanishes by `-- = 0`. Every preceding multiplier is nonzero, so A_j(p,z)=0 for every j.

### 2.3. p even and z=1

Here p=L−2 ≥ 2. Set k=p/2. There are two paths from `+^p - 0` to `+^(p-1) 0 - +`:

* Path I: move the zero to the right across k plus pairs, starting at relative slot L−1, crossing the seam. Total sign (−1)^k.
* Path II: at slots p,p+1,0 use `-0+ -> 0-+ -> -+0`. Move the resulting zero at slot 0 right across k−1 plus pairs. At slot p−2 use `0+- -> +-0`; at slot p−1 use `-0 -> 0-`. Total sign (−1)^(k+1).

The endpoint configurations are identical site by site, but signs are opposite. Hence their amplitudes and A_j(p,1) vanish. This is valid also at L=4.

### 2.4. z=0 (p=L−1 odd)

There is one minus in an otherwise all-plus word. The rule `-++ = ++-` moves it forward by two. There are therefore at most two independent amplitudes, one per site parity. They are linked as follows.

If L is divisible by 4, start with `+^(L-2) 00`. Move the first zero left across L/2−1 plus pairs so that the two zeros straddle the seam. Apply `+00 -> 00+` across the seam starting at L−2. The original configuration is recovered with sign (−1)^(L/2−1)=−1. Its amplitude is zero. Apply `(+-)+(-+)+2(00)=0` to the last two sites with the outside all plus. The two opposite-parity single-minus amplitudes sum to zero.

If L is 2 modulo 4, L ≥ 6. Start with `+^(L-3) 0+0`. Move the left zero left across L/2−2 plus pairs to site 1. Move the right zero left by two to L−3. Move the first zero left by two across the seam to L−1. The original configuration is recovered with total sign (−1)^(L/2)=−1. Its amplitude is zero. Apply `2(0+0)+(++-)-(+-+)=0` to the last three sites with outside all plus. The two opposite-parity single-minus amplitudes are equal.

Thus only one amplitude at cut 0 is needed also when z=0.

## 3. The all-plus and single-zero sectors

The all-plus configuration needs one amplitude. A single zero in an otherwise all-plus word has amplitudes b_j satisfying b_(j+2)=−b_j. On an even ring every site belongs to one of the two orbits of the step-two shift. Iterating L/2 times gives b_j=(−1)^(L/2)b_j. If L is 2 modulo 4 every amplitude vanishes. If L is divisible by 4, b_0 and b_1 determine all of them. No trigonometric functions or complex roots of unity are needed for this upper bound.

## 4. Conclusion of the upper bound

There are L/2 odd values p=1,3,...,L−1. Keep the amplitudes at A_0(p,L−p−1), the all-plus amplitude, and, only for L divisible by 4, two one-zero amplitudes. If these vanish, §§2–3 show the representatives vanish at every cut. §1 and `determined_by_one_minus_and_single_zero` imply that every amplitude vanishes. Evaluation on this finite set is a linear injection.

The dimension is at most L/2+3 if L is divisible by 4 and L/2+1 otherwise. The representative A(p,z) has magnetic weight p−1. All moves and all linear amplitude equations preserve weight. Equivalently restrict evaluation to a fixed-weight vector (extend by zero on other words); the same argument then gives a bound of one for each even weight 0,2,...,L, two for weight L−1 when L is divisible by 4, and zero for all other weights. This is the exact upper bound requested in PERIODIC_KERNEL.md.

For Lean, an efficient order is: prove the seam moves as lemmas for explicitly parameterized indexed configurations, or use a cut-indexed family `f_j` and cyclic word identities. Prove a generic two-step transport lemma for a function `Fin L → ℂ`; instantiate it for the single zero and single minus. Only the all-plus single-minus sector needs the two distinct seam cycles of §2.4. The linear-map injection follows without any statement about uniqueness of the rewrite path.

## 5. Local connection: an integer certificate instead of projector diagonalization

Let B be the 30×27 integer matrix of the five unnormalized spin-two bra relations on each of the two bonds of a triple, with all three possible spectator letters. Its rows are precisely the physical normalized-basis bra coefficients, up to nonzero overall factors. Let Q be the staggered three-site raising sum, with local -→+ coefficient 2(-1)^j. Let R be the 25×27 matrix of the rows in §0 (all pair positions and spectators, and the seven triple relations). All columns and rows are explicitly listed in `local_certificate.json`.

Choose 23 independent rows of B as B_I. The supplied exact certificate proves

    R Q^n = C_n B_I     (n = 0,1,2,3),
    Q^4 = 0.

All entries of C_n are integers; at most a few ground rows are needed for any test. This is enough to show every local amplitude rule annihilates every vector in the raised span of the ground kernel, without proving the reverse inclusion or computing the rank of a complex matrix. If the local raising phase is reversed, Q becomes −Q, so the same certificate applies with the factor (−1)^n. The raw matrices and row identities are checked exactly by `local_certificate.py` with SymPy. In official Lean, obtain B g=0 for the actual ground kernel using its spin-two projectors and the `ProjectionKernels` lemmas. Map the finite integer certificate to complex matrices, then apply each test row to the spanning vectors and use `Submodule.span_le` or linearity. Use `BlockTensor.coord` to pass to each fixed exterior fiber. This route requires matching the official definition of the local ground and raised subspaces; it does not silently assume that matching has already been formalized.

## 6. Integer virtual gauge for nonzero representatives and kernel membership

The usual AKLT matrices in the normalized physical basis are `sqrt(2) E`, `-Z`, `-sqrt(2) F`, with E=e_12, F=e_21, Z=diag(1,-1). Conjugate all three virtual matrices by the *same* invertible matrix diag(sqrt(2),1). The resulting tensors are

    A_+ = 2 E,   A_0 = -Z,   A_- = -F.

Trace amplitudes are unchanged, since this is a virtual similarity transformation, not a change of physical spin normalization. It eliminates every square root in the MPS proof. At coherent parameter t=1/2, the raised plus tensor at site j (one-based) is

    B_j = 2E - (-1)^j F.

Use the unraised triple tensor components as four columns V in integer arithmetic. The certificate script verifies B V=0. Each fixed exterior fiber of the trace MPS is a linear combination of these four columns (expand trace against the fixed exterior product). For a cyclic interval, cyclicity of trace places that interval first; the even total length guarantees compatible alternating raising phases across the seam. Applying the local raising transformation `(I+tq_1)(I+tq_2)(I+tq_3)` to a ground fiber gives a vector in the official raised span, since the product is the degree-three polynomial `Σ_{n=0}^3 t^n Q^n/n!`. This identity is also checked symbolically for the two phases. As the official local subspaces are graded by total physical weight, each weight component of the coherent MPS is in the common kernel. This is enough to identify the kernel basis; the separate tower raising relation required for the finite-difference proof can then be shown using the commuting on-site nilpotents.

On the representative `+^(2n+1) - 0^(L-2n-2)`, start at site 1. The zero count is even, so their tensor product is I. Since `(2E+F)(2E-F)=-2Z`, the amplitude is exactly

    tr[(-2Z)^n (2E+F)(-F)] = -2(-2)^n ≠ 0.

This works for every n=0,...,L/2−1. The all-plus coherent amplitude is `tr[(-2Z)^(L/2)]`, nonzero precisely for L divisible by 4. The all-plus ket separately belongs to the kernel for either even length. For L divisible by 4, use the two one-zero vectors whose amplitudes are `(-1)^k` at sites 2k and 2k+1 respectively, zero on the other parity. Their three-site fibers lie in the allowed span of the all-plus and one-zero local vectors; the only needed high-weight local combinations are `+++`, `+0+`, `++0-0++`. Direct verification of these allowed vectors can be done using the same integer local ground/raising generators. The dimensions above are therefore attained, once these local inclusions are connected to the official definitions.

## 7. Status and handoff

- `PeriodicWordReduction.lean` is a source-level draft adapted from the already verified `one_minus_left_sort`, not a compiled result. Compile it in the same environment after `WordReduction.lean`.
- `check_periodic_paths.py` checks each individual rewrite and exact accumulated multiplier; 4,088 one-minus linear words and 10,098 periodic canonical cases pass, together with the top-sector and one-zero seam cycles. The universal proof is §§1–4, not these finite tests.
- `local_certificate.py` / `local_certificate.json` provide 100 exact row identities with integer coefficients, Q^4=0 and symbolic integer-gauge MPS identities for both staggered phases.
- `LocalRowCertificate.lean` is a generated source-level implementation of the finite integer row identities, not independently compiled here. If a large `decide` proof is expensive, split the corresponding equality by row and column or use the sparse row expressions in the JSON.
- Neither Lean 4.35.0 nor the restricted official Challenge.lean is available in this thread's current filesystem. The official connection, cyclic configuration path lemmas, and final dimension theorem still need formalization and compiler validation. No submission, GitHub change, or official checker run has been performed.
