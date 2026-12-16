#!/usr/bin/env python3
"""PC-697: exact finite examples separating shell and individual-mode bounds.
No external packages; verifies identities using integers, not a stationary NLS run.
"""
from fractions import Fraction
from itertools import product
import sys


def determinant(a, b, c):
    return (a[0] * (b[1] * c[2] - b[2] * c[1])
            - b[0] * (a[1] * c[2] - a[2] * c[1])
            + c[0] * (a[1] * b[2] - a[2] * b[1]))


def check(d, R, box):
    N = R * box  # k = m/box; integer lattice radius of this shell
    assert N % 8 == 0
    # Store exact moments in s=|m|^2; t=|k/R|^2=s/N^2.
    columns = [[0] * 3 for _ in range(5)]
    for m in product(range(2 * N), repeat=d):
        s = sum(a * a for a in m)
        if not N*N <= s < 4*N*N:
            continue
        mult = 1 << sum(a > 0 for a in m)  # all signs, including axes once
        band = (0 if 16*s < 25*N*N else
                1 if 16*s < 36*N*N else
                2 if 16*s < 49*N*N else
                3 if 64*s == 225*N*N else 4)
        for p in range(3):
            columns[band][p] += mult * s**p
    assert all(column[0] > 0 for column in columns)
    D = [determinant(*(columns[:i] + columns[i+1:4])) for i in range(4)]
    assert min(D) > 0
    b = [-D[0], D[1], -D[2], D[3], 0]
    # Baseline spectral density R^{-d}, multiply each band by num[i]/den.
    den = (1 << R) * max(D[0], D[2])
    num = [den + ((1 << R) - 1) * v for v in b]
    assert min(num) > 0 and min(num) * (1 << R) == den
    errors = []
    for p in range(3):
        base = sum(v[p] for v in columns)
        weighted = sum(n * v[p] for n, v in zip(num, columns))
        errors.append(weighted - den * base)
    assert errors == [0, 0, 0]
    print(d, R, box, [v[0] for v in columns], Fraction(min(num), den),
          Fraction(num[3], den), errors)


if __name__ == "__main__":
    if not __debug__:
        sys.exit("Run without -O so all assertions are enabled")
    print("d R lambda [band0,band1,band2,sphere,other] min_ratio sphere_ratio [dM0,dM2,dM4] (common denominators cleared)")
    for d in (2, 3):
        for R, box in ((4, 2), (4, 4), (8, 4), (8, 8)):
            check(d, R, box)
    print("PASS: all tests used exact integers or rational numbers.")
