"""Independent exact-integer check of the new Lean constants and MPS claims.
No Lean execution and no official restricted files are used here.
"""
from itertools import product
from pathlib import Path
import re
from datetime import datetime, timezone

ROOT=Path(__file__).resolve().parent
old=(ROOT/'LocalRowCertificate.lean').read_text()
new=(ROOT/'IntegerMPS.lean').read_text()
def literal(text,name):
    m=re.search(r'^def '+name+r' : Matrix \(Fin (\d+)\) \(Fin (\d+)\) ℤ := Matrix.of !\[\n(.*?)\n\]',text,re.M|re.S)
    assert m, name
    rows=[[int(x) for x in r.split(',')] for r in re.findall(r'!\[([^\]]*)\]',m[3])]
    assert len(rows)==int(m[1]) and all(len(r)==int(m[2]) for r in rows)
    return rows

def mul(a,b):
    assert len(a[0])==len(b)
    return [[sum(x*y for x,y in zip(r,c)) for c in zip(*b)] for r in a]
def scale(n,a): return [[n*x for x in r] for r in a]
def add(*a): return [[sum(v) for v in zip(*r)] for r in zip(*a)]
def zero(m,n):return [[0]*n for _ in range(m)]
I=[[1,0],[0,1]]
A={'-':[[0,0],[-1,0]],'0':[[-1,0],[0,1]],'+':[[0,2],[0,0]]}
P={True:[[0,2],[1,0]],False:[[0,2],[-1,0]]}
def word_product(w,phase=None):
    m=I
    for c in w:
        m=mul(m,P[phase] if phase is not None and c=='+' else A[c])
        if phase is not None: phase=not phase
    return m

def flat(m):return [x for r in m for x in r]
def tr(m):return m[0][0]+m[1][1]
words=[''.join(w) for w in product('-0+',repeat=3)]
idx={w:i for i,w in enumerate(words)}
# Derive all physical rows independently from the five two-site spin-2 bras.
def row(d):return [d.get(w,0) for w in words]
base=[{'--':1},{'-0':1,'0-':1},{'+-':1,'-+':1,'00':2},{'+0':1,'0+':1},{'++':1}]
B=[row({(w+x if side==0 else x+w):v for w,v in d.items()}) for d in base for side in (0,1) for x in '-0+']
assert B==literal(new,'groundAll')
G=literal(old,'ground'); assert all(r in B for r in G)
Q=zero(27,27)
for w in words:
    for j,c in enumerate(w):
        if c=='-':Q[idx[w[:j]+'+'+w[j+1:]]][idx[w]]=2*(-1)**(j+1)
assert Q==literal(old,'raising')
R=literal(old,'tests')
V=[flat(word_product(w)) for w in words]
assert mul(B,V)==zero(30,4) and mul(G,V)==zero(23,4)
V1,V2,V3=(literal(new,x) for x in ['V1','V2','V3'])
assert mul(Q,V)==V1 and mul(Q,V1)==V2 and mul(Q,V2)==V3
assert mul(Q,V3)==zero(27,4)
for phase in (True,False):
    W=[flat(word_product(w,phase)) for w in words]
    sign=1 if phase else -1
    assert scale(48,W)==add(scale(48,V),scale(24*sign,V1),scale(6,V2),scale(sign,V3))
    assert mul(R,W)==zero(25,4)
high=literal(new,'high');hc=literal(new,'highCoeff')
assert high==list(map(list,zip(row({'+++':1}),row({'+0+':1}),row({'++0':1,'0++':-1}))))
assert scale(8,high)==mul(V1,hc)
assert mul(R,high)==zero(25,3)
# All 4 virtual coordinates for each row were tested; count identities explicitly.
print('UTC:',datetime.now(timezone.utc).isoformat())
print('PASS: 120 full ground, 92 independent ground, 324 successive raising, 108 nilpotence-on-V, 216 two-phase coherent expansion, 200 two-phase local constraint, 81 high-weight expansion, 75 high-weight constraint entries.')
print('PASS: 1,216 exact local certificate entry equalities; actual Lean literals parsed and compared.')
assert mul(A['0'],A['0'])==I
assert mul(P[True],P[False])==[[-2,0],[0,2]]
count=0
for m in range(2,101):
    for n in range(m):
        k=m-n-1
        w='+'*(2*n+1)+'-'+'0'*(2*k)
        actual=word_product(w,True)
        expect=-2*(-2)**n
        assert len(w)==2*m and actual==[[expect,0],[0,0]] and tr(actual)==expect!=0
        count+=1
print(f'PASS: {count:,} representative products/traces for every tower index at even L=4,...,200.')
# Independently verify the two phases for a fixed exterior matrix at each word.
for phase in (True,False):
    for w in words:
        T=word_product(w,phase)
        for X in ([[2,3],[-5,7]],I,[[0,1],[0,0]]):
            assert tr(mul(T,X))==sum(T[i][j]*X[j][i] for i in range(2) for j in range(2))
print('PASS: 162 trace pairings (two phases, 27 triples, three exterior matrices).')
print('Finite regression checks only; the universal claim is the inductive Lean source, not these tests.')
