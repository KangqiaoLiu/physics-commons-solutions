"""Compute and rationally reconstruct the degree 9--12 certificate candidates."""
import json
from pathlib import Path
import numpy as np
import sympy as sp
from dual_search import constraints, expectation, Q, comb, pi, linprog

def main():
    out=[]
    for J in range(9,13):
        rows=constraints(J); M=np.array(rows,float); norm=np.max(abs(M),axis=1)
        A=M[norm>0]/norm[norm>0,None]; rr=[r for r,v in zip(rows,norm) if v>0]
        eq=np.array([[1]*J,list(range(1,J+1))],float)
        ex=np.array([expectation(j) for j in range(1,J+1)],float)
        curv=np.array([comb(j,2) for j in range(1,J+1)],float)
        best=None
        for a in np.linspace(.22,.55,67):
            obj=pi*a*ex+8*pi*pi*a**4/9*curv
            fit=linprog(obj,A_ub=-A,b_ub=np.zeros(len(A)),A_eq=eq,b_eq=[-1,0],bounds=[(None,None)]*J,method='highs')
            if fit.success and (best is None or -fit.fun>best['bound']):
                best={'J':J,'a':float(a),'bound':float(-fit.fun),'c':fit.x.tolist()}
        if best is None:continue
        x=np.array(best['c']);res=A@x;mat=[[Q(1)]*J,[Q(j) for j in range(1,J+1)]];b=[-1,0];rank=2
        for i in np.argsort(abs(res)):
            if abs(res[i])>1e-5:break
            q=sp.Matrix(mat+[rr[i]]).rank()
            if q>rank:mat.append(rr[i]);b.append(0);rank=q
            if rank==J:break
        if rank==J:
            sol=list(sp.Matrix(mat).inv()*sp.Matrix(b));slack=[sum(a*b for a,b in zip(r,sol)) for r in rows]
            best['negative']=sum(bool(v<0) for v in slack);best['error']=float(max(abs(np.array(sol,float)-x)));best['exact']=[str(v) for v in sol]
        out.append(best)
    Path(__file__).with_name('higher_degree_results.json').write_text(json.dumps(out,indent=2))
if __name__=='__main__':main()
