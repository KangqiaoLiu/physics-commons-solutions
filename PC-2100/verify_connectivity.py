"""Exact supplementary checks of regular connectivity and incomplete layers.

All probability comparisons use integers or fractions. No official checker is invoked.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
import json
from verify import collision


def matching(n, b):
    if n == 2:
        return [(0, 1)]
    return [((2*j+b) % n, (2*j+1+b) % n) for j in range(n//2)]


def check_connectivity():
    checks = 0
    for n in range(2, 11):
        m = n//2
        for j in range(m):
            # Even when j=0, fix the current choice; this conditions on
            # more information than an observed prefix at a layer boundary.
            for b in (0, 1):
                windows = [(matching(n,b)[j:] + matching(n,b1) +
                            matching(n,b2))[:n]
                           for b1,b2 in product((0,1), repeat=2)]
                assert all(len(w) == n for w in windows)
                for mask in range(1, (1<<n)-1):
                    crosses = sum(any(((mask>>i)^(mask>>k)) & 1 for i,k in w)
                                  for w in windows)
                    assert crosses >= 2, (n,j,b,mask,crosses)
                    checks += 1
    return checks


def collision_prefix(n, q, gates):
    # Start from the two-copy measurement operator, a product of local D's.
    # Local factors are I, S, D, with traces tr(A) and tr(S A) below.
    # For each Haar pair twirl, project onto I and S_pair by solving
    # the two trace equations for the coefficients.
    D = q*q  # dimension of a single-copy pair
    tr = (q*q, q, q)
    trS = (q, q*q, q)
    terms = {(2,)*n: F(1)}
    for i,j in reversed(gates):
        nxt = defaultdict(F)
        for key, v in terms.items():
            a,b = key[i],key[j]
            T = tr[a]*tr[b]
            U = trS[a]*trS[b]
            ci = F(D*T-U, D*(D*D-1))
            cs = F(D*U-T, D*(D*D-1))
            for k,c in ((0,ci),(1,cs)):
                if c:
                    new = list(key)
                    new[i] = new[j] = k
                    nxt[tuple(new)] += v*c
        terms = {k:v for k,v in nxt.items() if v}
    # I, S and D each have expectation 1 in the doubled all-zero input.
    return sum(terms.values())


def check_partial():
    checks = 0
    for q in (2,3,5):
        for n in (4,6,8):
            m = n//2
            f1 = F(2,q*q+1)**m
            zh = F(2,q**n+1)
            for j in range(m+1):
                for b in (0,1):
                    assert collision_prefix(n,q,matching(n,b)[:j]) == F(2,q*q+1)**j
                    checks += 1
            for d in range(2,5):
                for j in range(1,m+1):
                    total = F(0)
                    for bits in product((0,1),repeat=d):
                        gates = [edge for b in bits[:-1] for edge in matching(n,b)]
                        gates += matching(n,bits[-1])[:j]
                        z = collision_prefix(n,q,gates)
                        if all(b==bits[0] for b in bits):
                            assert z == f1
                            checks += 1
                        if j==m:
                            assert z == collision(n,q,bits)
                            checks += 1
                        total += z
                    mean = total/2**d
                    assert mean >= F(1,2**(d-1))*f1
                    checks += 1
    return checks


if __name__ == '__main__':
    print(json.dumps({'cut_prefix_checks':check_connectivity(),
                      'partial_layer_assertions':check_partial()},indent=2))
