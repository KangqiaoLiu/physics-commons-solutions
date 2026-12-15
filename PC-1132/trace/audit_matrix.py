"""Independent integer consistency audit of the emitted Lean tables.
This does NOT replace the Lean proofs that identify analytic quantities.
Usage: python3 -B audit_matrix.py [path/to/SharpWitness.lean].
"""
import ast, re, sys, hashlib, datetime as dt
from pathlib import Path
def utc(): return dt.datetime.now(dt.timezone.utc).isoformat(timespec='seconds')
print('start:',utc())
if len(sys.argv)>1:
 s=Path(sys.argv[1]).read_text()
else:
 from flatten import flatten
 s,_=flatten('AnalyticConclusion')
print('witness sha256',hashlib.sha256(s.encode()).hexdigest())
M=10**60
def array(k):
 a=re.search(r'^def '+k+r' .*? := (!\[.*\])',s,re.M)[1]
 a=ast.literal_eval(a.replace('!',''))
 assert isinstance(a,list) and all(isinstance(e,int) for row in a for e in row)
 return a
def grid(k):
 p,r=re.search(r'^def '+k+r' .*? := RI.fromGrid \(10\^(\d+)\) \('+k+r'L i j\) (.*)$',s,re.M).groups()
 P=10**int(p)
 v=array(k+'L')
 if r.isdigit():w=[[int(r)]*len(row) for row in v]
 else:
  assert r=='('+k+'W i j)'
  w=array(k+'W')
 assert [len(q) for q in w]==[len(q) for q in v]
 return [[(z*P,(z+w[i][j])*P) for j,z in enumerate(row)] for i,row in enumerate(v)]
def ri(k):
 m=re.search(r'^def '+k+r' : (?:C|R)I :=\s*⟨+(-?\d+),\s*(-?\d+)⟩',s,re.M)
 return tuple(map(int,m.groups()))
def mul(a,b):
 p=[x*y for x in a for y in b]
 return min(p)//M,max(p)//M+1
def add(*items):return tuple(map(sum,zip(*items)))
def neg(a):return -a[1],-a[0]
def point(j):return M*j,M*j
def div(a,p):return a[0]//p,a[1]//p+1
def inv(a):
 assert 0<a[0]<=a[1]
 return M*M//a[1],M*M//a[0]+1
def margin(a,b):
 assert a[0]<=b[0]<=b[1]<=a[1],(a,b)
 return min(b[0]-a[0],a[1]-b[1])
def mag(a):return max(map(abs,a))
def gamma(side,i,j):
 if j!=1 or i==1:return point(0)
 if i==0:return div(point(11),25)
 l=div(point(3),500)
 return l if side else neg(l)
pi5=mul(ri('piBox'),div(point(1),5))
def y(i,j):
 if i>=8:return point(0)
 k=str((1,3,4,7)[i//2])
 c=mul(mul(ri('QBox1'),inv(ri('QBox'+k))),ri('targetExp'+k))
 v=point((1,-1)[i%2]) if i==j else add(pi5,neg(ri('DBox'+k))) if i%2 and j==i-1 else point(0)
 return mul(c,v)
J=grid('jetMatrixTable')
n=range(20);m=range(8)
assert len(J)==20 and all(len(q)==23 for q in J)
U=[]
for invside,rside,sgn in [('minus','Plus',1),('plus','Minus',-1)]:
 key=invside+'ApproxNum'
 assert re.search('^def '+key+r'.*\] i j \* 10\^20$',s,re.M)
 X=[[v*10**20 for v in row] for row in array(key)]
 assert len(X)==20 and all(len(q)==20 for q in X)
 b=grid('rhs'+rside+'Table');u=grid('U'+rside.lower()+'Table')
 assert len(b)==len(u)==20 and all(len(q)==8 for q in b+u)
 def signed(v):return v if sgn==1 else neg(v)
 def r(i,j):return add(point(int(i==j)),neg(signed(J[i][j+2])))
 def rhs(i,j):
  return add(y(i,j),*(mul(J[i][col],add(gamma(1,k,j),signed(gamma(0,k,j)))) for k,col in enumerate((0,1,22))))
 def resid(i,j):
  return add(point(-int(i==j)),*(mul((v,v),r(k,j)) for k,v in enumerate(X[i])))
 def bu(i,j):return add(*(mul((v-10**37,v+10**37),b[k][j]) for k,v in enumerate(X[i])))
 q=max(sum(mag(resid(i,j)) for i in n) for j in n)
 a=max(sum(abs(X[i][j]) for i in n) for j in n)
 assert q*10**26<M and 10**23*a*q < M*(M-q)
 print(invside, 'columns=20 max_1norm_times_scale=',a,'max_residual_times_scale=',q)
 print(rside,'rhs=160 min_margin=',min(margin(b[i][j],rhs(i,j)) for i in n for j in m))
 print(rside,'U=160 min_margin=',min(margin(u[i][j],bu(i,j)) for i in n for j in m))
 U.append(u)
for side,k in enumerate(('A1Table','A2Table')):
 a=grid(k)
 assert len(a)==23 and all(len(row)==8 for row in a)
 def z(i,j):
  if i<2 or i==22:return gamma(side,min(i,2),j)
  x=U[0][i-2][j]; y1=U[1][i-2][j]
  return div(add(x,neg(y1) if side else y1),2)
 print(k,'entries=184 min_margin=',min(margin(a[i][j],z(i,j)) for i in range(23) for j in m))
print('PASS: 40 residual column bounds; 320 rhs, 320 U, 368 A enclosures. End:',utc())
def imin(*xs):return tuple(map(min,zip(*xs)))
def row_lower(a):
 Z=div(point(391),1000);W=div(point(61),10000)
 D=div(point(18),100000);U0=div(point(48),100000);P=div(point(3),10**7)
 zz=point(0)
 return add(a[1],mul(Z,imin(zz,a[0])),mul(D,imin(zz,neg(a[2]))),mul(W,imin(zz,add(a[3],mul(Z,a[2])))),
  mul(U0,imin(zz,a[5],add(a[5],mul(Z,a[4])))),mul(P,add(imin(zz,a[6]),imin(zz,a[7]))))[0]
for k,c in [('A1Table',258),('A2Table',280)]:
 v=sum(max(-row_lower(row),-row_lower(list(map(neg,row)))) for row in grid(k))
 assert 100*v<c*M
 print('row norm',k,'times_scale=',v,'threshold=',c*M//100)
print('full audit ended',utc())
