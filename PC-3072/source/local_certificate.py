"""Exact finite rational certificates connecting the local rewrite rows to
an unraised two-bond AKLT ground space. No official files are used.
For each local row R and n=0,...,3 construct C with R Q^n = C B.
Consequently B g=0 implies R Q^n g=0 for every complex vector g.
"""
from itertools import product
from pathlib import Path
import json
import sympy as s

words=[''.join(x) for x in product('-0+',repeat=3)]
idx={w:i for i,w in enumerate(words)}
def row(d):
    return s.Matrix([[d.get(w,0) for w in words]])
def pairs(d):
    for side in (0,1):
        for x in '-0+':
            yield row({(w+x if side==0 else x+w):v for w,v in d.items()})
base_pair=[{'--':1},{'-0':1,'0-':1},{'+-':1,'-+':1,'00':2},{'+0':1,'0+':1},{'++':1}]
B=s.Matrix.vstack(*(r for d in base_pair for r in pairs(d)))
Q=s.zeros(27)
for w in words:
    for j,x in enumerate(w):
        if x=='-': Q[idx[w[:j]+'+'+w[j+1:]],idx[w]]=2*(-1)**(j+1)
assert Q**4==s.zeros(27)
extra=[{'00+':1,'+00':-1},{'++-':1,'-++':-1},{'++0':1,'0++':1},
       {'0-+':1,'-+0':-1},{'0+-':1,'+-0':-1},{'-+-':1,'0-0':-2},
       {'0+0':2,'++-':1,'+-+':-1}]
R=s.Matrix.vstack(*(r for d in base_pair[:3] for r in pairs(d)),*(row(d) for d in extra))
assert B.rank()==23 and R.rank()==19

def sparse_row(m):
    return [[i,str(x)] for i,x in enumerate(m) if x]

# Solve only once by selecting a basis of independent rows of B.
ind=list(B.T.rref()[1]); BI=B[ind,:]
cs=[]
for n in range(4):
    target=R*Q**n
    co,params=BI.T.gauss_jordan_solve(target.T)
    assert not list(params)
    c=co.T
    assert c*BI==target
    cs.append([sparse_row(c[i,:]) for i in range(c.rows)])

# The integer virtual gauge A+ = 2E, A- = -F, A0 = -Z is conjugate
# to the usual normalized physical AKLT tensors; no physical rescaling.
E=s.Matrix([[0,1],[0,0]]); F=E.T; Z=s.diag(1,-1); I=s.eye(2)
A={'-':-F,'0':-Z,'+':2*E}
V=s.Matrix([[m[i,j] for i in range(2) for j in range(2)]
            for w in words for m in [A[w[0]]*A[w[1]]*A[w[2]]]])
assert V.rank()==4 and B*V==s.zeros(B.rows,4)
# Independently verify the raised tensors at symbolic t and either parity.
t=s.symbols('t')
for sign in (1,-1):
    mats=[{**A,'+':A['+']+2*sign*(-1)**(j+1)*t*A['-']} for j in range(3)]
    W=s.Matrix([[s.expand(m[i,j]) for i in range(2) for j in range(2)]
                for w in words for m in [mats[0][w[0]]*mats[1][w[1]]*mats[2][w[2]]]])
    expQ=sum(((sign*t)**k/s.factorial(k)*Q**k for k in range(4)),s.zeros(27))
    assert (W-expQ*V).applyfunc(s.expand)==s.zeros(27,4)
    assert (R*W).applyfunc(s.expand)==s.zeros(R.rows,4)

# Explicit local high-weight vectors as combinations of raised MPS columns.
span=s.Matrix.hstack(*(Q**k*V for k in range(4)))
cols=list(span.rref()[1]); U=span[:,cols]
assert U.cols==8
high=s.Matrix.hstack(*(row(d).T for d in ({'+++':1},{'+0+':1},{'++0':1,'0++':-1})))
highco,params=U.gauss_jordan_solve(high)
assert not list(params) and U*highco==high

# Pair identity, enough for arbitrary-length representative amplitudes.
Bm=2*E+F; Bp=2*E-F
assert Bm*Bp==-2*Z and Bp*Bm==2*Z
assert s.trace(Bm*A['-'])==-2
assert s.trace(Z*Bm*A['-'])==-2

out={'word_order':words,'ground_rows':[sparse_row(B[i,:]) for i in range(B.rows)],
     'independent_ground_row_indices':ind,'rewrite_rows':[sparse_row(R[i,:]) for i in range(R.rows)],
     'raising_rows':[sparse_row(Q[i,:]) for i in range(27)],
     'certificate_by_power':cs,'raised_mps_basis_columns':cols,
     'high_weight_vectors':['+++','+0+','++0 - 0++'],
     'high_weight_coefficients':[[str(highco[i,j]) for i in range(highco.rows)] for j in range(highco.cols)],
     'formula':'For each n, C[n] * B[ind,:] = R * Q^n. Indices are zero-based. Coefficients are exact rational strings.'}
Path(__file__).with_name('local_certificate.json').write_text(json.dumps(out,indent=2)+'\n')
print(f'PASS: {R.rows*4} exact row certificates; rank B={B.rank()}, rank R={R.rank()}; Q^4=0; integer-gauge MPS fiber identities for both staggered phases; all three high-weight local vectors explicitly in the raised span.')
