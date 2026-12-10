"""Independent exact row checks for §5 on literal cyclic coordinates.
Tests arbitrary nonuniform complex matrix entries, not just charge-conserving
or Hermitian terms. Not a Lean or official checker run.
"""
from itertools import product
from fractions import Fraction as Q
from functools import reduce
from datetime import datetime, timezone

I=(1,0,0,1)
def mul(a,b):
    x,y,z,w=a; u,v,s,t=b
    return x*u+y*s,x*v+y*t,z*u+w*s,z*v+w*t
def trace(a): return a[0]+a[3]
def letter(j,x):
    return (0,0,-1,0) if x==-1 else (-1,0,0,1) if x==0 else (0,2,1 if j%2 else -1,0)
def raw(w): return trace(reduce(mul,(letter(j,x) for j,x in enumerate(w,1)),I))
def cfg(n,S): return tuple(0 if j in S else 1 for j in range(1,n+1))
def deficit(w): return len(w)-sum(w)
def tower(w,k): return raw(w) if deficit(w)==k else 0
def cos(j,k): return 1 if j%4==k%4 else -1 if j%2==k%2 else 0
def wave(w,p):
    if deficit(w)!=1:return 0
    return cos(p,w.index(0)+1)
def full(w):return int(deficit(w)==0)
def slots(r):return [2*(r+2)*(i+1) for i in range(4)]
def cut(n,r,t):return [(t+i)%n for i in range(r)]
def merge(w,I,b):
    x=list(w)
    for i,v in zip(I,b):x[i]=v
    return tuple(x)
def coeff(t,a,b):
    # Independent real and imaginary integer parts; depends on start and both
    # local configurations, with nonzero elements between different grades.
    u=sum((i+1)*(x+2) for i,x in enumerate(a));v=sum((i+3)*(x+2) for i,x in enumerate(b))
    return ((17*t+11*u+7*v+u*v)%31-15,(13*t+u+19*v+3*u*v)%37-18)
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def sub(x,y):return tuple(a-b for a,b in zip(x,y))
def scale(k,x):return tuple(k*a for a in x)
def sums(xs):return reduce(add,xs,(Q(0),Q(0)))
counts=dict(rows=0,columns=0,off_grade=0,wrapped=0,move=0,geometry=0,identities=0)
def row(n,r,t,w,psi):
    I=cut(n,r,t); a=tuple(w[i] for i in I); den=psi(w);assert den
    num=(0,0)
    for b in product((-1,0,1),repeat=r):
        x=merge(w,I,b); f=psi(x);c=coeff(t,a,b)
        if deficit(x)!=deficit(w):
            assert f==0
            if c!=(0,0):counts['off_grade']+=1
        num=add(num,scale(f,c));counts['columns']+=1
    counts['rows']+=1;counts['wrapped']+=int(t+r>n)
    return tuple(Q(v,den) for v in num)
def row_check(n,r,S,base,one):
    w=cfg(n,S); a=raw(w);assert a!=0
    out=[]
    for t in range(n):
        I=cut(n,r,t);P={i+1 for i in I};seen=S&P
        assert len(seen)<=1
        R=row(n,r,t,w,lambda x:tower(x,len(S)))
        if not seen:assert R==base[t]
        else:
            j=next(iter(seen));assert t+r<=n
            for k in P:
                new=(S-{j})|{k}; assert raw(cfg(n,new))==cos(j,k)*a
                counts['move']+=1
            assert R==one[j][t]
        out.append(R)
    total=sums(out)
    F=sums(base)
    eps={j:sums(sub(one[j][t],base[t]) for t in range(n)) for j in S}
    assert total==add(F,sums(eps.values()));counts['identities']+=1
    return total

def check(n,r):
    e=slots(r);o=[x+1 for x in e];allpos=e+o
    if n%4==0:tests=[{e[0],e[1]}]
    else:tests=[{e[i],o[(i+1)%4]} for i in range(4)]+[{e[0],e[1],e[2],o[3]},{o[0],o[1],o[2],e[3]}]
    for S in tests:
        assert all(r<j and j+r<=n for j in S)
        assert all(abs(j-k)>r for j in S for k in S if j!=k)
        assert sum(j%2 for j in S)%2==(n%4==2)
        counts['geometry']+=1
    f=cfg(n,set());base=[row(n,r,t,f,full) for t in range(n)]
    one={}
    for j in {j for S in tests for j in S}:
        w=cfg(n,{j});one[j]=[row(n,r,t,w,lambda x:wave(x,j%2)) for t in range(n)]
        assert all(one[j][t]==base[t] for t in range(n) if j-1 not in cut(n,r,t))
    vals=[row_check(n,r,S,base,one) for S in tests];F=sums(base)
    if n%4==0:
        assert add(vals[0],F)==add(sums(one[e[0]]),sums(one[e[1]]))
    else:
        assert sub(sums(vals[:4]),sums(vals[4:]))==scale(2,F)
    counts['identities']+=1

print('UTC start:',datetime.now(timezone.utc).isoformat(),flush=True)
for r in range(1,5):
    b=4*(2*r+1)*(r+4)
    for seam in (0,2):
        n=b+(seam-b%4)%4
        check(n,r)
        print(f'PASS n={n}, r={r}, n mod 4={seam}',flush=True)
# Larger arbitrary-size geometry tests, independent of the matrix enumeration.
for r in range(1,501):
    b=4*(2*r+1)*(r+4);e=slots(r);o=[x+1 for x in e]
    for seam in (0,2):
        n=b+(seam-b%4)%4
        tests=[{e[0],e[1]}] if seam==0 else [{e[i],o[(i+1)%4]} for i in range(4)]+[{e[0],e[1],e[2],o[3]},{o[0],o[1],o[2],e[3]}]
        for S in tests:
            assert all(r<j and j+r<=n for j in S)
            assert all(abs(j-k)>r for j in S for k in S if j!=k)
            assert sum(j%2 for j in S)%2==(seam==2)
            counts['geometry']+=1
print('Exact checks:',counts,flush=True)
print('All exact tests passed; NOT Lean verification.',flush=True)
print('UTC end:',datetime.now(timezone.utc).isoformat(),flush=True)
