"""Equation (15) at n=3; observed no-signalling is insufficient.
This separate elementary example does not assert quantum realizability.
"""
from itertools import product
from collections import Counter
settings=list(product(range(2),repeat=3))
P={}
for x,y,z in settings:
    P[x,y,z]=Counter()
    for s,t in product(range(2),repeat=2):
        a=x^t
        b=(x^s^t) if y==0 else t
        c=(s,t)[z]
        P[x,y,z][a,b,c]+=1
for w in settings:
    assert sum(P[w].values())==4
    for i in range(3):
        v=w[:i]+(1-w[i],)+w[i+1:]
        for a in settings:
            b=a[:i]+(1-a[i],)+a[i+1:]
            assert P[w][a]+P[w][b]==P[v][a]+P[v][b]
z=(0,0,0)
terms=[P[z][z]]+[P[x][x] for x in settings if sum(x)==1]+[P[x][z] for x in [(1,1,0),(1,0,1)]]
assert terms==[1,0,0,0,0,0]
print('NS marginals verified; terms with common denominator 4:',terms,'; Hardy score 1/4')
