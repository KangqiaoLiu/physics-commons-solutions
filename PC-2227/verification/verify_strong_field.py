#!/usr/bin/env python3
from fractions import Fraction as Q
from math import comb

words = 0
for v in range(4, 15):
    counts = [0]*(v+1)
    first = [0]*(v+1)
    factorial_second = [0]*(v+1)
    energy_first = [0]*(v+1)
    energy_second = [0]*(v+1)
    for w in range(1 << v):
        n = w.bit_count()
        rot = ((w << 1) | (w >> (v-1))) & ((1 << v)-1)
        k = (w & ~rot).bit_count()
        zz = v - 2*(w ^ rot).bit_count()
        assert zz == v - 4*k
        counts[n] += 1
        first[n] += k
        factorial_second[n] += k*(k-1)
        energy_first[n] += zz
        energy_second[n] += zz*zz
    for n, count in enumerate(counts):
        assert count == comb(v, n)
        m = v - n
        assert Q(first[n],count) == Q(n*m, v-1)
        assert Q(factorial_second[n],count) == Q(n*(n-1)*m*(m-1),(v-1)*(v-2))
        variance = Q(energy_second[n],count)-Q(energy_first[n],count)**2
        assert variance == Q(16*n*m*(n-1)*(m-1), (v-1)**2*(v-2))
    words += sum(counts)
    print(f"V={v}: all {sum(counts)} words checked; Dicke leakage variance identities passed")
assert Q(6,32)<Q(1,4)
assert 1-Q(3,32)>Q(1,2)
print(f"{words} cyclic words passed; exact strong-field thresholds passed.")
