"""Use a separately written verifier to rule out F>L and retain all near-tight leaves."""
import json, pathlib, hashlib, subprocess, tempfile, itertools, collections
p=pathlib.Path(__file__).parent.resolve()
file=p/'src/certificate.json'
if hashlib.sha256(file.read_bytes()).hexdigest()!='96c52e330ebfa9c053aad4969ffba717e5f2de522d42ca4ccd662ebdff27c998': raise ValueError('wrong source')
a=json.loads(file.read_text())
W=[tuple(x) for x in a['weights']]; P=a['fees']; A=a['witness']
def ck(val):
 if not val: raise ArithmeticError('validation failed')
ck(len(W)==1260 and all(len(row)==36 for row in W) and len(P)==len(A)==36)
ck(all(type(t)==int for row in W+[P,A] for t in row) and min(P)>=0 and max(map(abs,A))<=1)
ck(sum(sum(abs(x) for x in row) for row in W)<800000000 and sum(P)<150000000)
ck(sum(abs(sum(x*y for x,y in zip(row,A))) for row in W)-sum(abs(x)*y for x,y in zip(A,P))==112271808)
# Construct a cover directly: images of each chosen representative cover remaining prefixes.
def arr(k): return abs(k)-1
def sg(k):return (k>0)-(k<0)
actions=[]
for pi in a['symmetries']:
 ck(all(type(i)==int for i in pi) and sorted(map(abs,pi))==list(range(1,37)))
 ck(sorted(map(abs,pi[:6]))==list(range(1,7)) and [P[arr(k)] for k in pi]==P)
 # Compare the columns' action on a deterministic strategy via W g, not W g^T.
 inv=[0]*36
 for i,k in enumerate(pi):inv[arr(k)]=sg(k)*(i+1)
 ck(collections.Counter(tuple(row[arr(k)]*sg(k) for k in inv) for row in W)==collections.Counter(W))
 actions.extend([pi[:6],[-t for t in pi[:6]]])
todo=set(itertools.product((-1,0,1),repeat=6)); R=[]
while todo:
 r=min(todo); R.append(r);cov={tuple(r[arr(k)]*sg(k) for k in pi) for pi in actions}
 ck(r in cov)
 todo-=cov
print('covered 729 prefixes with',len(R),'representatives',flush=True)
# These proposed caps are untrusted inputs, read from the original replay; validated inductively below.
caps=list(map(int,(p/'src/replay_output.txt').read_text().split('suffix maxima:')[1].splitlines()[0].split()))
ck(len(caps)==31 and min(caps)>=0 and max(caps)<110000000)
payload=[len(R)]+[z for fee,col in zip(P,zip(*W)) for z in (fee,*col)]+caps+[z for row in R for z in row]
with tempfile.TemporaryDirectory() as d:
 out=d+'/proof'
 subprocess.run(['c++','-std=c++17','-O3','-march=native',str(p/'local.cpp'),'-o',out],check=True)
 subprocess.run([out],input=' '.join(map(str,payload))+'\n',text=True,check=True)
