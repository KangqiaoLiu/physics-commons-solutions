# Additional independent checks

UTC output excerpts for the exact split-interval proof, rational certificate,
the final text, and the Fourier sign convention. These scripts tested either
the source or finite instances and are distinct from the Lean kernel checks.
The original challenge checksum and local runtime version have been omitted.

```text
2026-12-15T14:51:54Z
2026-12-15T14:51:54.568121+00:00
v1/v2 ['228ab975a477d054ef0218be4b877b48ec419b355ab31cb860cc66170b9b36b3', '27be0494f0505261b6396ec78e94e314d633109589674784d3a34d51f7b171bc']
11-line merger theorem hash 2c0766e172e88656f9ca471a37e10896e14ec054371cc05839e25af164b39ffa
8 band roots; 54 valid contiguous merges; all 62 singleton leaves with direct exact decision.
Rounded edge pairs 2015
Restoring original 8 band proofs, dropping 62 singleton proofs and 1 merger gives byte-identical v1.
All theorem statements, objective, remaining definitions, analytic proofs and the d>=65 branch retained.
PASS structural audit; no compilation or checker invoked.
2026-12-15T14:51:54.662202+00:00
```

```text
2026-12-15T14:51:58.167356+00:00
Solution SHA-256 27be0494f0505261b6396ec78e94e314d633109589674784d3a34d51f7b171bc bytes 1660249
Definitions and exact target signatures: match. Simple marker scan passed.
Ten coefficients independently enclosed; weighted truncation budget: 45400712033/207360000000000 < 9/40000
Reconstructed numerator 20x20 and denominator 20 coefficients from original finite product; exact match.
400/400 exact Bernstein tests, max |ratio| 0.016920590400849807 at (19, 19)
finite edge tests 2015 minimum normalized slack (Fraction(5521, 240000), 12)
large d normalized slack = 1/32 + 15/32 /d
PASS: finite/discrete and continuous Bernstein scalar certificate audit, not a Lean verdict.
2026-12-15T14:51:58.704581+00:00
```

```text
2026-12-15T14:52:42.546659+00:00
v1 1646619 228ab975a477d054ef0218be4b877b48ec419b355ab31cb860cc66170b9b36b3
v2 1660249 27be0494f0505261b6396ec78e94e314d633109589674784d3a34d51f7b171bc
independently checked merge lemma bytes 540 2c0766e172e88656f9ca471a37e10896e14ec054371cc05839e25af164b39ffa
merged 3 12
merged 13 20
merged 21 28
merged 29 32
merged 33 40
merged 41 48
merged 49 56
merged 57 64
Remaining source token sequence identical; all 62 singleton tests and 8 assembled bands unchanged.
```

```text
2026-12-15T14:59:19Z
24425 a3c19cec81e574ed2b1405bfee04c20b3a8dfea9ce5ff4fc6424ee07cb4102c9
In fact, the trace of $K_iF_{j,b}F_{k,c}$ and the trace with the last two factors swapped are complex conjugates. With $\beta=i^b$ and $\gamma=i^c$, multiplying their half-sum by $\Im(\overline\beta\gamma)$ and summing proves the displayed identity. The two traces before taking the half-sum each have magnitude at most $r\sqrt{m_
a3c19cec81e574ed2b1405bfee04c20b3a8dfea9ce5ff4fc6424ee07cb4102c9  proof.md
proof a3c19cec81e574ed2b1405bfee04c20b3a8dfea9ce5ff4fc6424ee07cb4102c9
tail 45400712033/207360000000000 < 9/40000
dimensions 3 12 minimum slack 5521/240000
dimensions 13 20 minimum slack 42559/1200000
dimensions 21 32 minimum slack 132433/1920000
dimensions 33 64 minimum slack 450737/3840000
checked edge pairs 2015
N,D polynomial coefficient arrays match formal input exactly.
exact Bernstein comparisons 400 max ratio 136773890562855065202330560183/8083281216711317715000000000000 ~ 0.016920590400849807
large-d affine slack positive.
exit=0
2026-12-15T14:59:20Z
```

```text
2026-12-15T15:00:23Z
Old prose SHA-256 f275b98543444a022d0a53d95b7ba03570fd147e5df1fa84419e57bb47ddcf60 24163 bytes
Current prose SHA-256 a3c19cec81e574ed2b1405bfee04c20b3a8dfea9ce5ff4fc6424ee07cb4102c9 24425 bytes
Exactly two line replacements: line 21 inserted the original Fourier citation; line 176 clarified complex phase notation. All other 300 lines match.
2026-12-15T15:00:23Z
```

```text
2026-12-15T15:01:04Z
d=3..12: 65 exact pairs; min f=-0.0289348116499, max skew=0.0485487451579, endpoint slack >= 0.0230041666667
d=13..20: 124 exact pairs; min f=-0.0130334096981, max skew=0.045784075643, endpoint slack >= 0.0354658333333
d=21..32: 306 exact pairs; min f=-0.00922913960506, max skew=0.0384286925162, endpoint slack >= 0.0689755208333
d=33..64: 1520 exact pairs; min f=-0.00646135285363, max skew=0.0299430935481, endpoint slack >= 0.117379427083
Analytic majorant 0.000218946335035687 < 0.000225; large-d margin over RHS = 1/32+15/(32d).
400 reconstructed numerator and 20 denominator coefficients equal Lean literals, 400 exact Bernstein inequalities pass (max |n|/u=16920590400.8 <= 2e10).
627 size/mode Fourier controls (d=3..35): max direct shift 1.52e-14, power 5.65e-14, block 8.47e-14, overlap 1.24e-16, score 1.78e-14.
No Lean invocation and no author file modified.
2026-12-15T15:01:05Z
```

