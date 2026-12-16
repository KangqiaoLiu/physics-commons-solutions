"""Independent singlet evaluation and exact Schur-complement certificate, #1060."""
from fractions import Fraction as F
from decimal import Decimal as D, getcontext, ROUND_CEILING
import json, hashlib, pathlib
here=pathlib.Path(__file__).resolve().parent
file=here/'src/certificate.json'
if hashlib.sha256(file.read_bytes()).hexdigest()!='96c52e330ebfa9c053aad4969ffba717e5f2de522d42ca4ccd662ebdff27c998':
    raise ArithmeticError('wrong data')
def ck(condition):
    if not condition: raise ArithmeticError('invalid certificate')
a=json.loads(file.read_text())
X,Y,W,P=[a[k] for k in ('alice','bob','weights','fees')]
ck(len(X)==36 and len(Y)==len(W)==1260)
for x,y,z,d in X+Y:
    ck(all(type(i)==int for i in (x,y,z,d)) and d>0 and x*x+y*y+z*z==d*d)
# Compute exact row scores by integer dot products and rational denominators.
R=[sum(F(w*sum(x[k]*y[k] for k in range(3)), x[3]*y[3]) for w,x in zip(row,X))
   for y,row in zip(Y,W)]
def slope(scale):
    return sum(scale*r//1 for r in R)-sum(P)*scale
L=112271808
Q=slope(10**15)
print('Lower numerator at 1e15:', Q)
ck(Q==180002420851136069977008 and L*10**27<623723878097*Q)
# Seek good positive diagonal weights using decimal approximations only.
getcontext().prec=48
def normalize_products(T,Z):
    vectors=[]; norms=[]
    for row in T:
        v=[sum(w*z[k] for w,z in zip(row,Z)) for k in range(3)]
        n=sum(u*u for u in v).sqrt()
        norms.append(n); vectors.append([u/n for u in v])
    return vectors,norms
X0=[[D(v)/x[3] for v in x[:3]] for x in X]
for _ in range(18):
    Y0,U=normalize_products(W,X0)
    X0,V=normalize_products(zip(*W),Y0)
# Now discard all decimal values. The remaining checks use only integers.
T=10**18; S=10**45
r=[int((u*T).to_integral_value(rounding=ROUND_CEILING))+10 for u in U]
c=[int((v*T).to_integral_value(rounding=ROUND_CEILING))+10 for v in V]
ck(min(r)>0)
b=[(S*T+x-1)//x for x in r]
ck(all(x*y>=S*T for x,y in zip(b,r)))
G=[[int(i==j)*c[i]*(S//T)-sum(row[i]*row[j]*y for row,y in zip(W,b))
    for j in range(36)] for i in range(36)]
prev=1
for i in range(36):
    p=G[i][i]
    ck(p>0)
    for j in range(i+1,36):
        for k in range(j,36):
            q,h=divmod(p*G[j][k]-G[j][i]*G[i][k],prev)
            ck(h==0)
            G[j][k]=G[k][j]=q
    prev=p
ql=F(slope(10**24),10**24)
qh=F(sum(r)+sum(c),2*T)-sum(P)
ck(0<ql<=qh)
print('Strictly positive leading principal minors: 36')
print('Fixed W,p rational axes lower slope:',ql)
print('Fixed W,p all-dim upper slope:',qh)
lo=L/qh; hi=L/ql
lower=lo*10**24//1; upper=hi*10**24//1+1
print('Best labelled-axis crossing times 1e24 in',lower,upper)
print('Width in units of 1e-24:',upper-lower)
