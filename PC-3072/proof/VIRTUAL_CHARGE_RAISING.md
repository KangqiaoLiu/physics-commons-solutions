# The physical raising recurrence from the virtual charge
A square-free or subset expansion of the product is unnecessary. Work in
the existing integer gauge: at site `j` (zero-based),
`A_j(+)=2E+(-1)^j F`, `A_j(-)=-F`, and `A_j(0)=-Z`,
where `E=|1><2|`, `F=|2><1|`, and `Z=diag(1,-1)`. Write
`J=diag(1,0)` for the virtual charge, and `m(+)=1`, `m(0)=0`, `m(-)=-1`.
The single-site matrix identity is
$$
[J,A_j(s)]-m(s)A_j(s)
 = \begin{cases}2(-1)^j A_j(-)&s=+,\\ 0 &s=0,-.\end{cases}
$$
Indeed `[J,E]=E`, `[J,F]=-F`, and `[J,Z]=0`.
On the ordered product, the sum of the commutator insertions telescopes
by the Leibniz rule to `[J, A_0(s_0)\cdots A_{n-1}(s_{n-1})]`, whose
trace is zero. Thus the actual coherent vector `v` satisfies, entrywise,
`(Qv)(s)=-(sum_j m(s_j)) v(s)` for the physical staggered raising
operator with matrix element `2(-1)^j` from minus to plus. This is an
entry identity and does not say that `v` is an eigenvector of `Q`.
All contributing inputs have total charge exactly two below the output.
Projecting the input onto weight `2k` gives the exact recurrence
`Q v_k = -2(k+1) v_{k+1}`. Rescale by `(-2)^k k!` to get a unit
step along the available nonzero tower levels. A truncated finite
difference induction avoids assumptions beyond the highest included level.

The small-size independent integer regression `check_virtual_raising.py`
checks 9,841 configurations of lengths 0 through 8. This is a regression
of the sign and normalization, not a substitute for the universal argument
or official Lean verification.

## Connecting this identity to the energy-spacing argument
The charge average is not required as an integral. Componentwise charge
filtering of each official embedded range-r term produces exactly the
filter of their sum. It leaves the energy on every definite-charge
eigenstate unchanged. For a term starting in a marked block one can move
the coordinate cut to the start of that whole block. All preceding
blocks have even length, so the moved cut has the same integer-gauge
phase. The window lies in that block and its successor, even at the
periodic seam. Fixed-outside configuration replacement is then ordinary
word replacement, and the rank-one exterior cancels in the normalized
row. This explains why only the active bit in the two adjacent blocks can
matter. The lower-energy recurrence uses the resulting initial segment,
not the finite 9,841-case diagnostic above.

The off-support bracket simplifies independently: split the commuting
site derivations into the r sites of the term and the complementary
sites that annihilate it. Every complementary derivation also
annihilates all powers of the sum of the supported derivations applied
to the term (the sums commute). The supported derivations cube to zero,
and a factor of exponent at least three is forced in every product of
2r+1 of them. Thus the bracket of order 2r+1 is zero, for each term and
then the full filtered Hamiltonian. This argument does not require
translation invariance.
