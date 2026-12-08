"""Optional numerical discovery of a degree-15 polynomial; the exact verifier is authoritative. Writes a separate candidate file."""
from dual_search import *
from fractions import Fraction as Q
from scipy.optimize import linprog
import time

def H(j,left,step):
 n=2*j;D=n+2;a=[Q(0)]*(D+1)
 for p in range(j):
  A=n-2*p-left
  if A<=0:continue
  c=Q(6*(-1)**p*comb(n,p),2**(n-1)*factorial(n+2))
  for k in range(D+1): a[k]+=c*comb(D,k)*A**(D-k)*(-step)**k
 return a

def rows(J,sub=1,fs=1):
 rr=[]
 for l in range(fs):
  L=Q(l,fs);step=Q(1,fs)
  b=[bernstein([(-comb(j,k)*L**(j-k)*step**k) for k in range(j+1)],J) for j in range(1,J+1)]
  for k in range(J+1):
   row=[v[k] for v in b]
   if any(row):rr.append(row)
 for l in range(J*sub):
  D=2*J+2; b=[bernstein(H(j,Q(2*l,sub),Q(2,sub)),D) for j in range(1,J+1)]
  for k in range(D+1):
   row=[v[k] for v in b]
   if any(row):rr.append(row)
 return rr

if __name__=='__main__':
 for J,sub,fs in [(15,4,1)]:
  rr=rows(J,sub,fs);M=np.array(rr,float);norm=np.max(abs(M),axis=1);A=M/norm[:,None]
  eq=np.array([[1]*J,list(range(1,J+1))],float);ex=np.array([expectation(j) for j in range(1,J+1)],float);curv=np.array([comb(j,2) for j in range(1,J+1)],float)
  best=None
  for a in [0.34]:
   fit=linprog(pi*a*ex+8*pi*pi*a**4/9*curv,A_ub=-A,b_ub=np.zeros(len(A)),A_eq=eq,b_eq=[-1,0],bounds=[(None,None)]*J,method='highs',options={'dual_feasibility_tolerance':1e-9,'primal_feasibility_tolerance':1e-9})
   if fit.success and (best is None or -fit.fun>best[0]):best=(-fit.fun,a,fit.x,min(A@fit.x))
  print(J,sub,fs,best,flush=True)
  if best and best[0]>.79786:
   import sympy as sp
   x=best[2];mat=[[Q(1)]*J,[Q(j) for j in range(1,J+1)]];b=[-1,0];rank=2
   for i in np.argsort(abs(A@x)):
    if abs((A@x)[i])>1e-5:break
    q=sp.Matrix(mat+[rr[i]]).rank()
    if q>rank:mat.append(rr[i]);b.append(0);rank=q
    if rank==J:break
   if rank==J:
    sol=[Q(v) for v in sp.Matrix(mat).inv()*sp.Matrix(b)];slack=[sum(a*b for a,b in zip(r,sol)) for r in rr]
    neg=sum(v<0 for v in slack);print('exact',neg,max(abs(np.array(sol,float)-x)),flush=True)
    if neg==0:
     import json
     out={'coefficients':[str(v) for v in sol],'scale':str(Q(str(best[1])).limit_denominator(10000)),'real_subdivisions':sub,'fourier_subdivisions':fs,'approximate_bound':best[0]}
     open(f'candidate_degree{J}.json','w').write(json.dumps(out,indent=2))
