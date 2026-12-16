"""Independent exact verifier of PC-282 witness in parent REPLAY.log. Standard Python only."""
from itertools import product
from fractions import Fraction as F
from ast import literal_eval
from pathlib import Path
from sys import argv
from math import prod
data=Path(argv[1]).read_text().split('cut solo pair weight\n')[1]
bits=list(product((0,1), repeat=3))
table={(a,x):0 for a in bits for x in bits}
total=F(0); rows=0
for line in data.strip().splitlines():
    if not line.strip() or not line.startswith(('0 ','1 ','2 ')):continue
    rows+=1
    idx,substr=line.split(' ',1)
    substr,w=substr.rsplit(' ',1)
    j=int(idx); A,BC=literal_eval(substr.replace(') (','), ('))
    assert len(A)==2 and set(A)<=set([0,1])
    assert len(BC)==4 and set(BC)<=set(range(4))
    assert F(w)>0
    total+=F(w)
    for x in bits:
        y,z=x[:j]+x[j+1:]
        pair=divmod(BC[2*y+z],2)
        a=pair[:j]+(A[x[j]],)+pair[j:]
        table[a,x]+=F(w)
assert total==1
print(rows,"strategy weights positive, sum", total)
# Projectors in the |0>, |1> order, numerator matrices at each x for a=0,1.
P=(((1,-8,64),(64,8,1)),((1,2,4),(4,-2,1)))
for a,x in table:
    probs=[P[u][v] for u,v in zip(x,a)]
    hv=sum(c*prod(col) for c,col in zip((1024,64,1),zip(*probs)))
    den=1025*prod(m[0]+m[2] for m in probs)
    assert F(hv,den)==table[a,x]
for x in bits:
    assert sum(table[a,x] for a in bits)==1
    for j in range(3):
        y=tuple(1-a if i==j else a for i,a in enumerate(x))
        for a in bits:
            b=tuple(1-c if i==j else c for i,c in enumerate(a))
            assert table[a,x]+table[b,x]==table[a,y]+table[b,y]
for a,x in table:
    assert table[a,x]==table[a[1:]+a[:1],x[1:]+x[:1]]==table[a[::-1],x[::-1]]
print("64/64 quantum probabilities verified; normalization, nonsignalling and full permutation symmetry checked exactly")
zz=(0,0,0)
hardy=[table[a,a] for a in bits if sum(a)==1]+[table[zz,x] for x in bits if sum(x)==2]
assert not any(hardy)
assert table[zz,zz]==F(9216,11259625)
print("All six one- and two-flip forbidden probabilities are zero. Hardy success =",table[zz,zz])
