#!/usr/bin/env python3
"""Reconstruct 64 rational Born probabilities and an independent S2 mixture.
Run: python3 verify.py. No dependencies, files, randomness or network.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product, permutations
from math import prod

# Each row: isolated-party outputs f(0)f(1); 2-bit outputs as digits
# 2*a_j+a_k at inputs 00,01,10,11 of the other two parties; total weight.
# For each row choose (isolated, first of pair, second of pair) uniformly over
# all six permutations, with multiplicity. The row fractions sum to one.
rows = [
    ("00","0212", 9216,11259625),
    ("00","3212", 215744,33778875),
    ("01","3003", 9216,11259625),
    ("10","0213", 12288,11259625),
    ("10","2213", 52352,33778875),
    ("10","3222", 36928,2598375),
    ("10","3310", 64,5125),
    ("11","2310", 1202432,33778875),
    ("11","3120", 141408,11259625),
    ("11","3212", 7885058,33778875),
    ("11","3310", 19888,1351155),
    ("11","3332", 5392274,33778875),
    ("11","3333", 5705181,11259625),
]
bits = tuple(product((0,1),repeat=3))

def require(ok,msg):
    if not ok:
        raise ValueError(msg)

def born(a,x):
    # Unnormalized kets for the two outcomes at each input.
    bases = (((1,-8),(8,1)),((1,2),(-2,1)))
    kets = [bases[t][o] for t,o in zip(x,a)]
    return F((32*prod(v[0] for v in kets)+prod(v[1] for v in kets))**2,
             (32**2+1)*prod(m*m+n*n for m,n in kets))

def verify():
    D = defaultdict(F)
    require(sum(F(p,q) for f,g,p,q in rows)==1, "normalization of weights")
    for f,g,p,q in rows:
        require(p>0 and q>0 and len(f)==2 and set(f)<=set("01")
                and len(g)==4 and set(g)<=set("0123"), "row format")
        for i,j,k in permutations(range(3)):
            for x in bits:
                a = [None]*3
                a[i] = int(f[x[i]])
                a[j],a[k] = divmod(int(g[2*x[j]+x[k]]),2)
                D[tuple(a),x] += F(p,6*q)
    for x in bits:
        require(sum(D[a,x] for a in bits)==1, "unit mass")
        for a in bits:
            require(D[a,x]==born(a,x), f"mismatch at {a}|{x}")
        for i in range(3):  # two-party marginals do not depend on omitted input
            other = tuple(x[j] ^ int(i==j) for j in range(3))
            for b in product((0,1),repeat=2):
                def marginal(u):
                    return sum(D[a,u] for a in bits if a[:i]+a[i+1:]==b)
                require(marginal(x)==marginal(other), "observed signalling")
    z = (0,0,0)
    penalties = [D[a,a] for a in bits if sum(a)==1] + [D[z,x] for x in bits if sum(x)==2 and x[0]]
    score = D[z,z]-sum(penalties)
    require(not any(penalties) and score==F(9216,11259625), "Hardy value")
    print("PASS: 13 positive row weights sum to 1, each symmetrized over 6 permutations.")
    print("PASS: all 64 rational Born probabilities, 8 normalizations and nonsignalling marginals.")
    print("PASS: all five penalties vanish; H =", score, "> 0.")
if __name__ == "__main__":
    verify()
