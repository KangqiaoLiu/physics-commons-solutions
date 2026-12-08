"""Exact finite-size transfer computations. All weights are integers after multiplying by K^2 per edge."""
from fractions import Fraction as F
from pathlib import Path
from decimal import Decimal,localcontext
import json
K=10**12
wx_same=K**4+K**3+K**2+K+1
wx_diff=K**3+3*K**2+K
wy_same=K**4+3*K**2+1
wy_diff=5*K**2
assert F(wx_diff,wx_same)<F(2,K)
assert F(wy_diff,wy_same)<F(2,K)
q=F(8,K); a=64*q
assert 10**6*a/(1-a)<F(1,1000)
tanh=F(K*K-1,K*K+1)
assert 1+tanh*tanh*F(999,1000)>F(199,100)
# The right half's free/free marginal. Column transfer uses x bonds between
# columns, y bonds within each periodic column. The same exact K as the theorem.
def calc(L):
 N=1<<L; mask=N-1
 v=[]
 for s in range(N):
  n=(s^(((s<<1)&mask)|(s>>(L-1)))).bit_count()
  v.append(wy_same**(L-n)*wy_diff**n)
 x=[wx_same**(L-i)*wx_diff**i for i in range(L+1)]
 b=v[:]
 for _ in range(L-1):
  b=[v[s]*sum(x[(s^t).bit_count()]*b[t] for t in range(N)) for s in range(N)]
 z=sum(b);i=0;j=L//2
 cor=F(sum(w*(1 if ((s>>i)^(s>>j))&1==0 else -1) for s,w in enumerate(b)),z)
 # Boundary changes 2->0 give K^spin. Use K-scaled integer factors.
 f=[K*K if s&1 else 1 for s in range(N)];g=[K*K if s>>j&1 else 1 for s in range(N)]
 z10=sum(w*p for w,p in zip(b,f));z01=sum(w*p for w,p in zip(b,g));z11=sum(w*p*q for w,p,q in zip(b,f,g))
 ratio=F(z*z11,z10*z01)
 assert ratio==1+tanh*tanh*cor
 assert cor>F(999,1000) and ratio>F(199,100)
 def fmt(x):
  with localcontext() as c:
   c.prec=32;return str(Decimal(x.numerator)/Decimal(x.denominator))
 return dict(L=L,separation=j,correlation=fmt(cor),one_minus_correlation=fmt(1-cor),mixed_difference_ratio=fmt(ratio),strict_ratio_gt_1_99=True)
if __name__=='__main__':
 out=[calc(L) for L in range(3,8)]
 for r in out: print(r)
 print('All exact arithmetic assertions passed.')
 Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2))
