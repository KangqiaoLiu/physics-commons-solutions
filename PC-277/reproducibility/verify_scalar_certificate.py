#!/usr/bin/env python3
"""
Exact rational arithmetic verification of the scalar certificate in Appendix A
of "Optimality and rigidity for the Collins–Gisin–Linden–Massar–Popescu
inequality with arbitrary measurements on maximally entangled states".

Checks:
  1. Exact rounding weight sum (1550) and exact rational truncation budget
     45400712033 / 207360000000000 < 9 / 40000.
  2. Exact rational enclosures c_a / 10^12 <= r_a < (c_a + 1) / 10^12 for a = 1..10
     via Bernoulli numbers and high-precision pi bounds (sympy).
  3. All 496 finite rational pairs (d, h) for 2 <= d <= 32, 1 <= h < d, and
     the corresponding scalar inequality (6.4).
  4. Exact polynomial identity N(theta, zeta) = 10^12 D_*(theta) f(theta, zeta)
     and all 400 exact rational bivariate Bernstein inequalities for d >= 33.

Dependencies: Python 3 standard library + sympy.
"""

from fractions import Fraction as F
from math import comb
import sympy as sp

C_INT = [
    261799387799,
    75362478042,
    19606915981,
    4954856459,
    1242203718,
    310774174,
    77707647,
    19427797,
    4857004,
    1214254,
]
EPS = F(9, 40000)


def f_rational(d: int, h: int) -> F:
    """Evaluate ten-term rational approximation f(1/d, 1 - h/d) exactly."""
    theta = F(1, d)
    zeta = 1 - F(h, d)
    Q = F(1)
    total = F(0)
    for k in range(1, 20):
        Q_prev = Q
        Q = Q * (zeta + k * theta) / (1 + (k + 1) * theta)
        if k % 2 == 1:
            E_k = (
                ((1 + theta) * (zeta**k) - Q) / theta
                - F((k + 1) * (k + 2), 2) * Q
                + F(k * (k + 1), 2) * Q_prev
            )
            total += C_INT[(k - 1) // 2] * E_k
    return total / (10**12)


def verify_truncation_budget() -> None:
    weight_sum = sum(1 + 4 * a * a for a in range(1, 11))
    assert weight_sum == 1550

    # Exact rational enclosure of pi via Machin's formula (alternating arctan series)
    def atan_partial(inv_x: int, terms: int) -> F:
        return sum(
            F((-1) ** i, (2 * i + 1) * (inv_x ** (2 * i + 1)))
            for i in range(terms)
        )

    pi_lo = 16 * atan_partial(5, 30) - 4 * atan_partial(239, 29)
    pi_hi = 16 * atan_partial(5, 29) - 4 * atan_partial(239, 30)
    assert pi_lo < pi_hi

    for a in range(1, 11):
        B2a = sp.bernoulli(2 * a)
        pref = F(int(abs(B2a.p)), int(B2a.q)) * F(2 * (2 ** (2 * a - 1) - 1), int(sp.factorial(2 * a)))
        r_lo = pref * ((pi_lo / 2) ** (2 * a - 1))
        r_hi = pref * ((pi_hi / 2) ** (2 * a - 1))
        assert F(C_INT[a - 1], 10**12) <= r_lo
        assert r_hi < F(C_INT[a - 1] + 1, 10**12)

    q = F(1, 4)
    tail = (
        F(4, 3)
        * (q**11)
        * (
            F(485, 1) / (1 - q)
            + F(88, 1) * q / ((1 - q) ** 2)
            + F(4, 1) * q * (1 + q) / ((1 - q) ** 3)
        )
    )
    budget = F(1550, 10**12) + tail
    assert budget == F(45400712033, 207360000000000)
    assert budget < EPS
    print(f"Truncation budget: {budget} ({float(budget):.12f}) < 9/40000 ({float(EPS):.12f})")


def verify_finite_regime() -> None:
    bands = [
        (2, 2, F(-29, 1000), F(0, 1)),
        (3, 12, F(-29, 1000), F(49, 1000)),
        (13, 20, F(-14, 1000), F(46, 1000)),
        (21, 32, F(-10, 1000), F(39, 1000)),
    ]
    total_pairs = 0
    for lo, hi, l_bound, u_bound in bands:
        min_f = F(1)
        max_diff = F(0)
        for d in range(lo, hi + 1):
            row = {h: f_rational(d, h) for h in range(1, d)}
            for h in range(1, d):
                val = row[h]
                diff = abs(row[d - h] - val)
                assert val >= l_bound, (d, h, float(val))
                assert diff <= u_bound, (d, h, float(diff))
                min_f = min(min_f, val)
                max_diff = max(max_diff, diff)
                total_pairs += 1
            L = l_bound - EPS
            T = u_bound + 2 * EPS
            lhs = L + F(1, 3) - 6 * (1 - F(2, d)) * T
            rhs = F(d + 1, 32 * d)
            assert lhs >= rhs, (d, float(lhs), float(rhs))
        print(
            f"d={lo}..{hi}: min f = {float(min_f):.9f} (>= {float(l_bound):.3f}), "
            f"max |f(1-zeta)-f(zeta)| = {float(max_diff):.9f} (<= {float(u_bound):.3f})"
        )
    assert total_pairs == 496
    print(f"Finite exact rational checks passed: {total_pairs} pairs (d=2..32).")


def verify_bernstein_regime() -> None:
    t, z = sp.symbols("t z")
    D_poly = sp.prod(1 + a * t for a in range(2, 21))
    N_poly = sp.Integer(0)
    for k in range(1, 20, 2):
        R_k = sp.prod(z + a * t for a in range(1, k + 1))
        H_k = sp.prod(1 + a * t for a in range(k + 2, 21))
        R_prev = sp.prod(z + a * t for a in range(1, k))
        H_prev = sp.prod(1 + a * t for a in range(k + 1, 21))
        numer = sp.Poly(sp.expand((1 + t) * (z**k) * D_poly - R_k * H_k), t, z)
        assert all(p >= 1 for (p, _), coef in numer.terms() if coef != 0)
        quot = sum(coef * (t ** (p - 1)) * (z**q) for (p, q), coef in numer.terms())
        N_poly += C_INT[(k - 1) // 2] * (
            quot
            - sp.Integer((k + 1) * (k + 2) // 2) * R_k * H_k
            + sp.Integer(k * (k + 1) // 2) * R_prev * H_prev
        )
    Np = sp.Poly(sp.expand(N_poly), t, z)
    Dp = sp.Poly(sp.expand(D_poly), t)
    assert Np.degree(t) <= 19 and Np.degree(z) <= 19 and Dp.degree(t) == 19

    b = [[F(comb(i, p), comb(19, p)) if p <= i else F(0) for p in range(20)] for i in range(20)]
    N_coef = [[F(int(Np.coeff_monomial((t**p) * (z**q))), 33**p) for q in range(20)] for p in range(20)]
    D_coef = [F(int(Dp.nth(p)), 33**p) for p in range(20)]
    T_mid = [[sum(b[i][p] * N_coef[p][q] for p in range(20)) for q in range(20)] for i in range(20)]

    lo_ratio = F(1)
    hi_ratio = F(-1)
    for i in range(20):
        u_i = sum(b[i][p] * D_coef[p] for p in range(20))
        assert u_i > 0
        for j in range(20):
            n_ij = sum(T_mid[i][q] * b[j][q] for q in range(20))
            assert abs(n_ij - 11 * (10**9) * u_i) <= 2 * (10**10) * u_i
            ratio = n_ij / ((10**12) * u_i)
            lo_ratio = min(lo_ratio, ratio)
            hi_ratio = max(hi_ratio, ratio)
    assert F(1, 50) + EPS < F(1, 48)
    print(
        f"Bernstein exact rational checks passed: 400 inequalities; "
        f"ratio n_ij / (10^12 u_i) in [{float(lo_ratio):.9f}, {float(hi_ratio):.9f}] "
        f"contained in [-0.009, 0.031]."
    )


if __name__ == "__main__":
    verify_truncation_budget()
    verify_finite_regime()
    verify_bernstein_regime()
    print("PASS: Complete exact rational scalar certificate verified.")
