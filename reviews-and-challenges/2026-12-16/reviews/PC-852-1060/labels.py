"""Physical relabelling of repeated qubit axes; deterministic witness and all singlet scores."""
import json,hashlib,pathlib
from collections import defaultdict
from fractions import Fraction as F
file=pathlib.Path(__file__).resolve().parent/'src/certificate.json'
def ck(t):
    if not t: raise ArithmeticError('repeated-axis check failed')
ck(hashlib.sha256(file.read_bytes()).hexdigest()=='96c52e330ebfa9c053aad4969ffba717e5f2de522d42ca4ccd662ebdff27c998')
a=json.loads(file.read_text())
def coord(z): return tuple(F(v,z[3]) for v in z[:3])
def orient(v): return 1 if next(t for t in v if t)>0 else -1
def axis(v): return tuple(orient(v)*x for x in v)
A=list(map(coord,a['alice']));B=list(map(coord,a['bob']))
ck(len(set(map(axis,A)))==36)
M=defaultdict(lambda:[0]*36)
for y,w in zip(B,a['weights']):
    t=M[axis(y)]; s=orient(y)
    for i,v in enumerate(w): t[i]+=s*v
print('Bob labels, directed vectors, unoriented axes:',len(B),len(set(B)),len(M))
ck(len(M)==1101)
for i in range(36):
    for k in range(3):
        ck(sum(w[i]*y[k] for w,y in zip(a['weights'],B))==sum(w[i]*y[k] for y,w in M.items()))
print('Exact column/vector equalities verified:',36*3)
z=a['witness']
F0=sum(abs(sum(x*u for x,u in zip(r,z))) for r in M.values())-sum(abs(x)*p for x,p in zip(z,a['fees']))
print('Witness score with a single Bob response per unoriented axis:',F0)
ck(F0==112271808)
