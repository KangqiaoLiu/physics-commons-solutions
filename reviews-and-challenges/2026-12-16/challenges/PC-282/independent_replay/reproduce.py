from itertools import product
from fractions import Fraction as Q
from math import prod
import numpy as np
import sympy as sp
from scipy.optimize import linprog

triples=list(product(range(2),repeat=3))
cells=list(product(triples,repeat=2))
directions=(1,-8),(1,2)
def probability(s,a):
    pairs=[directions[i] if j==0 else (-directions[i][1],directions[i][0]) for i,j in zip(s,a)]
    return Q((32*prod(u for u,v in pairs)+prod(v for u,v in pairs))**2, 1025*prod(u*u+v*v for u,v in pairs))
target=[probability(s,a) for s,a in cells]
assert all(sum(target[8*i:8*(i+1)])==1 for i in range(8))
score=probability((0,0,0),(0,0,0))-sum(probability(s,a) for s,a in [
    ((1,0,0),(1,0,0)),((0,1,0),(0,1,0)),((0,0,1),(0,0,1)),((1,1,0),(0,0,0)),((1,0,1),(0,0,0))])
assert score==Q(9216,11259625)
vertices=[]; settings=[]
for k in range(3):
    l,m=[j for j in range(3) if j!=k]
    for solo in product(range(2), repeat=2):
        for pair in product(range(4), repeat=4):
            settings.append((k,solo,pair))
            vertices.append([int(a[k]==solo[s[k]] and 2*a[l]+a[m]==pair[2*s[l]+s[m]]) for s,a in cells])
M=np.array(vertices,dtype=int).T
# Floating LP is search only; the 64 equalities and positivity are verified exactly below.
sol=linprog(np.zeros(len(vertices)),A_eq=M,b_eq=[float(x) for x in target],bounds=(0,None),method='highs')
assert sol.success,sol.message
support=np.flatnonzero(sol.x>1e-10)
S=sp.Matrix(M[:,support]); t=sp.Matrix([sp.Rational(x.numerator,x.denominator) for x in target])
weights,_=S.gauss_jordan_solve(t)
assert all(x>=0 for x in weights) and sum(weights)==1 and S*weights==t
print('Verified',len(cells),'rational probabilities; Hardy score',score,'; support size',len(support))
print('cut solo pair weight')
for i,w in zip(support,weights): print(*settings[i],w)
