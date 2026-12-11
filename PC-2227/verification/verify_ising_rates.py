#!/usr/bin/env python3
"""Exact rational checks for the two signs of the Ising joint Chernoff bound."""
from fractions import Fraction as Q
from math import isqrt


def exponential(x):
    """Return exact rational lower and upper bounds by the Taylor tail."""
    if x < 0:
        lo, hi = exponential(-x)
        return 1 / hi, 1 / lo
    assert x < 2
    term = total = Q(1)
    for j in range(1, 21):
        term *= x / j
        total += term
    return total, total + (term * x / 21) / (1 - x / 22)


def cosh_upper(x):
    return (exponential(x)[1] + exponential(-x)[1]) / 2


def abs_sinh_upper(x):
    x = abs(x)
    return (exponential(x)[1] - exponential(-x)[0]) / 2


def sqrt_upper(x):
    scale = 10**16
    q = (x.numerator * scale**2) // x.denominator
    bound = Q(isqrt(q) + 1, scale)
    assert bound**2 > x
    return bound


def certify(sign, lam, mu, rate):
    b = sign * lam - mu
    rho_upper = (
        exponential(mu)[1] * cosh_upper(b)
        + sqrt_upper(exponential(2 * mu)[1] * abs_sinh_upper(b)**2
                     + exponential(-2 * mu)[1])
    )
    lhs_upper = cosh_upper(mu) * rho_upper / 2  # g=1
    rhs_lower = exponential(lam / 4 - rate)[0]
    assert lhs_upper < rhs_lower
    # Rational interval of width 1e-8 printed with exact decimal endpoints.
    decade = 10**8
    upper = -((-lhs_upper.numerator * decade) // lhs_upper.denominator)
    lower = rhs_lower.numerator * decade // rhs_lower.denominator
    assert upper < lower
    print(f'{sign:+d}: lhs <= {upper // decade}.{upper % decade:08d}'
          f' < {lower // decade}.{lower % decade:08d} <= rhs; rate > {rate}')


if __name__ == '__main__':
    certify(+1, Q(31, 100), Q(1, 10), Q(409, 10000))
    certify(-1, Q(21, 40), Q(-17, 100), Q(578, 10000))
    print('Both exact rational certificates passed; no floating-point arithmetic.')
