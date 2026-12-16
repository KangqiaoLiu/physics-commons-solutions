"""Independent audit of PC-852/#1060 from certificate.json, with no supplied symmetries.
Python 3.11+, standard library. Arguments: path to certificate.json.
"""
from itertools import permutations, product
from math import lcm
from collections import Counter
from fractions import Fraction
from hashlib import sha256
import sys, json
raw=open(sys.argv[1],'rb').read()
c=json.loads(raw)
print('certificate SHA256:',sha256(raw).hexdigest())
W,A,B,p,a=c['weights'],c['alice'],c['bob'],c['fees'],c['witness']
n,d=36,6
assert len(W)==len(B)==1260 and len(A)==len(p)==len(a)==n
assert all(len(r)==n for r in W)
assert all(type(x)==int for y in W+A+B+[p,a] for x in y)
assert all(t>0 and t*t==u*u+v*v+w*w for u,v,w,t in A+B)
assert all(x in (-1,0,1) for x in a)
def dot(x,y):return sum(u*v for u,v in zip(x,y,strict=True))
def normalize(r):
    sign=next((1 if v>0 else -1 for v in r if v),1)
    return tuple(sign*x for x in r)
L=sum(abs(dot(a,r)) for r in W)-dot(p,map(abs,a))
assert L==112271808
print('witness',L)
# Reconstruct signed point group by all 6! first-column permutations.
# A sign choice for column zero determines the other five signs from
# Gram entries. Recover the other 30 signed columns by their rows of G[:,0:6].
cols=list(zip(*W))
G=[[dot(r,s) for s in cols[:d]] for r in cols]
lookup={tuple(t*x for x in g):(j,t) for j,g in enumerate(G) for t in (1,-1)}
assert len(lookup)==2*n
G0=G[:d]; assert all(G0[0])
unoriented=Counter(normalize(r) for r in W)
actions=[]
for perm in permutations(range(d)):
    for sign in (1,-1):
        s=tuple(sign*G0[0][i]//G0[perm[0]][perm[i]] for i in range(d))
        if any(G0[i][j]!=s[i]*s[j]*G0[perm[i]][perm[j]] for i in range(d) for j in range(d)):continue
        action=[lookup[tuple(s[i]*g[perm[i]] for i in range(d))] for g in G]
        assert sorted(j for j,t in action)==list(range(n))
        assert sorted(j for j,t in action[:d])==list(range(d))
        assert [p[j] for j,t in action]==p
        assert Counter(normalize([t*r[j] for j,t in action]) for r in W)==unoriented
        actions.append(tuple(action))
group=set(actions)
assert len(group)==120
def compose(g,h):return tuple((g[j][0],g[j][1]*t) for j,t in h)
assert all(compose(g,h) in group for g in group for h in group)
prefix=set(product((-1,0,1),repeat=d)); orbits=[]
while prefix:
    b=min(prefix); orbit={tuple(t*b[j] for j,t in g[:d]) for g in group}
    assert orbit<=prefix
    orbits.append(len(orbit));prefix-=orbit
print('signed automorphisms recovered:',len(group),'prefix orbits:',len(orbits),'sizes:',sorted(orbits))
assert len(orbits)==21 and sum(orbits)==3**6
# Are the supplied signed permutations plus negatives exactly the generated group?
supplied={tuple((abs(y)-1,t*(1 if y>0 else -1)) for y in g) for g in c['symmetries'] for t in (1,-1)}
print('supplied with negation equals Gram reconstruction:',supplied==group)
assert supplied==group
# Compute exact Q with a common denominator, no per-row rounding.
u,v=lcm(*(a[3] for a in A)),lcm(*(b[3] for b in B))
axes=[[a[i]*(u//a[3]) for a in A] for i in range(3)]
num=sum(dot([dot(r,x) for x in axes],b[:3])*(v//b[3]) for r,b in zip(W,B))-sum(p)*u*v
q=Fraction(num,u*v);eta=L/q
assert q>0
print('Q*10^15 global floor:',int(q*10**15))
print('eta upper, 36-places floor, plus one ulp is strict:',int(eta*10**36))
assert int(eta*10**36) < eta*10**36 < int(eta*10**36)+1
assert eta < Fraction(112271808*10**15,180002420851136069977008) < Fraction(623723878097,10**12)
print('PASS')
