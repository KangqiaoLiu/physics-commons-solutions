#!/usr/bin/env python3
"""Exact certificates of uniform lower bounds outside the selected charge.
Case splits reduce all integer occupations to endpoints or affine rays.
"""
from fractions import Fraction as Q
import sys
print(sys.version.split()[0])
d=Q(1,100)
b=d*d/128
# All K >= 1 satisfy delta<=d. The active Hermitian part is >=-5d-b,
# the imaginary part is bounded by 2d+b (sqrt(3)<2).
s=2*d+b
a=1-6*d
assert s<Q(21,1000)
# j atomic holes, q mobile. Uniform charge shift i*(q-j).
assert 1-4*s>Q(9,10)                             # j<=2,q<=2j, j!=q
assert Q(1,2)-s>Q(47,100)                      # q>2j, per q
assert a-2*(5*d+b)>0
assert 3*(a-2*(5*d+b))-2>Q(1,2)                # j>=3,q<=2j
print("profile all-sector certificates (exact):",
      "small-j imbalance",1-4*s,
      "large q per particle",Q(1,2)-s,
      "large j at j=3",3*(a-2*(5*d+b))-2)
# Boundary theorem: y=all particles outside f, j holes; charge j+1 is original.
B=Q(251,50)
Lambda=100
Gamma=20
rho=Q(1,4)
assert 20-3*B-rho>4
assert Lambda/2-Gamma*Q(4,3)-B-rho>17
assert Lambda-rho>99
print("boundary all-sector periodic certificates (exact):",
      "q<=3j, j>=1",20-3*B-rho,
      "q>3j imbalance per particle",Q(Lambda,2)-Gamma*Q(4,3)-B-rho,
      "vacuum",Lambda-rho)
# Explicit integer cross-checks; not the proof of uniformity.
cnt=0
for j in range(121):
    for q in range(241):
        if q!=j:
            hh=j*a-(5*d+b)*q-2
            ii=abs(q-j)-s*q
            assert max(hh,ii)>Q(47,100)
            cnt+=1
        if q!=j+1:
            hh=20*j-B*q-rho
            ii=Lambda*abs(q-j-1)-Gamma*(j+q)-B*q-rho
            assert max(hh,ii)>4
            cnt+=1
print("explicit integer occupation cross-checks",cnt)
