"""Search compactly supported nonnegative test functions for the number-variance lower bound."""
from fractions import Fraction as Q
from math import comb, factorial, pi
import numpy as np
from scipy.optimize import linprog
from pathlib import Path
import json

def bernstein(a,D):
    return [sum(a[i]*Q(comb(k,i),comb(D,i)) for i in range(min(k,len(a)-1)+1)) for k in range(D+1)]
def H_coeff(j,l):
    n=2*j;D=n+2
    a=[Q(0) for i in range(D+1)]
    for p in range(j):
        A=n-2*p-2*l
        if A<=0:continue
        c=Q(6*(-1)**p*comb(n,p),2**(n-1)*factorial(n+2))
        for k in range(D+1): a[k]+=c*comb(D,k)*A**(D-k)*(-2)**k
    return a

def expectation(j):
    n=2*j
    return sum(Q(2*(-1)**p*comb(n,p)*(n-2*p)**(n+1),2**(n-1)*factorial(n+1)) for p in range(j))
def constraints(J):
    # Coefficients of 1-F(u) = -sum c_j u^j. Its positivity follows from Bernstein coefficients.
    rows=[]
    for k in range(1,J+1):
        rows.append([-Q(comb(k,j),comb(J,j)) if j<=k else Q(0) for j in range(1,J+1)])
    # Piecewise polynomial g=3 r f(r)/pi. Bernstein coefficients on each interval.
    for l in range(J):
        D=2*J+2
        b=[bernstein(H_coeff(j,l),D) for j in range(1,J+1)]
        for k in range(D+1):
            row=[v[k] for v in b]
            if any(row):rows.append(row)
    return rows

def run():
    result=[]
    for J in range(2,9):
        rows=constraints(J);A=np.array(rows,float); norm=np.max(abs(A),axis=1);A=A[norm>0]/norm[norm>0,None]
        eq=np.array([[1]*J,list(range(1,J+1))],float);ex=np.array([expectation(j) for j in range(1,J+1)],float);curv=np.array([comb(j,2) for j in range(1,J+1)],float)
        best=None
        for a in np.linspace(.22,.8,117):
            obj=pi*a*ex+8*pi*pi*a**4/9*curv
            fit=linprog(obj,A_ub=-A,b_ub=np.zeros(len(A)),A_eq=eq,b_eq=[-1,0],bounds=[(None,None)]*J,method='highs')
            if fit.success and (best is None or -fit.fun>best['bound']):
                best={'J':J,'a':float(a),'bound':float(-fit.fun),'c':fit.x.tolist()}
        print(best,flush=True);result.append(best)
    Path(__file__).with_name('dual_results.json').write_text(json.dumps(result,indent=2))
if __name__=='__main__':run()
