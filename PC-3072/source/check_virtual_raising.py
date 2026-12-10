#!/usr/bin/env python3
"""Exact tiny-system regression of the virtual-charge derivation of Q."""
from itertools import product

P = ((0, 2, 1, 0), (0, 2, -1, 0))
T = {-1: (0, 0, -1, 0), 0: (-1, 0, 0, 1)}
I = (1, 0, 0, 1)


def mul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h


def amp(word):
    m = I
    for i, v in enumerate(word):
        m = mul(m, P[i % 2] if v == 1 else T[v])
    return m[0] + m[3]


def main():
    count = 0
    for n in range(9):
        for s in product((-1, 0, 1), repeat=n):
            charge = sum(s)
            row = sum(2*(-1)**j * amp(s[:j] + (-1,) + s[j+1:])
                      for j, v in enumerate(s) if v == 1)
            assert row == -charge * amp(s), (s, row, charge, amp(s))
            count += 1
    print(f"PASS: {count:,} integer identities over all strings for 0 <= n <= 8")


if __name__ == "__main__":
    main()
