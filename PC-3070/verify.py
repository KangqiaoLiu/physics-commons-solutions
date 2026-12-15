#!/usr/bin/env python3
"""Diagnostics for the PC-3070 quadratic variational formula."""
from collections import defaultdict
import sys
import numpy as np
import scipy
from scipy.integrate import solve_ivp
from scipy.optimize import linprog
from scipy.sparse.csgraph import shortest_path

print("Python", sys.version.split()[0], "NumPy", np.__version__, "SciPy", scipy.__version__, flush=True)

def transport(A, p, q, phi=lambda x:x*x):
    n=len(p)
    d,pre=shortest_path(A,directed=False,return_predecessors=True)
    equality=np.r_[np.kron(np.eye(n),np.ones((1,n))),np.tile(np.eye(n),(1,n))]
    res=linprog(phi(d).ravel(),A_eq=equality,b_eq=np.r_[p,q],method='highs')
    assert res.success,res.message
    plan=[]
    for u in np.argsort(res.eqlin.marginals[:n]):
        for v in range(n):
            w=res.x[u*n+v]
            if w<1.e-13:continue
            path=[v]
            while path[-1]!=u:
                path.append(pre[u,path[-1]])
            plan.append((path[::-1],w))
    return res.fun,plan

def histogram(A,p,q,plan,phi):
    n=len(p); bins=[defaultdict(float,{0:p[i]}) for i in range(n)]
    def move(i,j,k,w):
        assert abs(sum(bins[i].values())-bins[i][k])<2.e-8
        assert bins[i][k]>=w-2.e-8
        bins[i][k]-=w
        bins[j][k+int(A[i,j])]+=w
    for path,w in plan:
        h=0
        for i,j in zip(path,path[1:]):
            move(i,j,h,w)
            h+=int(A[i,j])
    assert max(abs(np.array([sum(b.values()) for b in bins])-q))<2.e-8
    return sum(w*phi(k) for row in bins for k,w in row.items())

rng=np.random.default_rng(307015)
deviation=0.; entries=0
for r in range(160):
    n=int(rng.integers(3,10)); A=np.zeros((n,n))
    for i in range(1,n):
        nbrs=set([int(rng.integers(i))]+np.flatnonzero(rng.random(i)<.29).tolist())
        for j in nbrs:A[i,j]=A[j,i]=1 if r%2 else int(rng.integers(1,7))
    p,q=rng.dirichlet(2*np.ones(n),size=2)
    phi=lambda x:x*x
    opt,plan=transport(A,p,q,phi)
    entries+=len(plan)
    deviation=max(deviation,abs(histogram(A,p,q,plan,phi)-opt))
assert deviation<1.e-7
print("Quadratic schedules: 160 graphs,",entries,"routes; max objective error",deviation,flush=True)

def update_moments(Y,Q,R1,R2):
    P,U,V=Y.reshape(3,-1)
    return np.r_[Q@P,Q@U+R1@P,Q@V+2*R1@U+R2@P]

def pulses(A,p,q,K):
    n=len(p);nz=A>0; m=A[nz].min()
    eta=np.exp(-K*m/2); delta=eta**2
    assert min(p.min(),q.min())>eta
    opt,plan=transport(A,p-eta,q-eta)
    r=p.copy();Y=np.r_[r,np.zeros(2*n)]
    Sigma_e=np.zeros((n,n)); M_e=np.zeros((n,n)); dr=stat=0.
    for path,w in plan:
        for u,v in zip(path,path[1:]):
            a=nz.astype(float);a[u,v]=a[v,u]=0
            lap=np.diag(a.sum(axis=1))-a
            I=[i for i in range(n) if i not in (u,v)]
            H=np.zeros(n);H[u]=1
            H[I]=np.linalg.solve(lap[np.ix_(I,I)],-lap[I,u])
            assert min(H)>-1.e-14 and max(H)<1+1.e-14
            H=np.clip(H,0,1)
            C=delta*a;C[u,v]=C[v,u]=1-delta*(lap@H)[u]
            z=1/np.expm1(K*A[u,v]); b=H+z
            f=C*b[:,None]
            assert np.min(f[nz])>0.
            stat=max(stat,np.max(abs((f/b[:,None])-(f/b[:,None]).T)))
            lam=np.log(r[u]/(r[u]-w))
            assert r[u]-w>0.
            # One unit per pulse, exactly rescalable to any prescribed total duration.
            def ode(t,Y):
                mu=r.copy()
                mu[u]=r[u]*np.exp(-lam*t)
                mu[v]+=r[u]-mu[u]
                R=(lam*mu[u]*f/mu[:,None]).T
                Q=R-np.diag(R.sum(axis=0))
                return update_moments(Y,Q,R*A,R*A*A)
            sol=solve_ivp(ode,(0,1),Y,rtol=6.e-13,atol=5.e-15,method='DOP853')
            assert sol.success
            Y=sol.y[:,-1];r[u]-=w;r[v]+=w
            dr=max(dr,max(abs(Y[:n]-r)))
            i,j=np.nonzero(np.triu(nz))
            F=np.log(b[i])-np.log(b[j])
            J=C[i,j]*(H[i]-H[j])
            mobility=f[i,j].copy()
            mask=abs(F)>1.e-12;mobility[mask]=J[mask]/F[mask]
            Sigma_e[i,j]+=w*J*F; M_e[i,j]+=w*mobility
    mean=Y[n:2*n].sum();second=Y[2*n:].sum()
    B=0.
    for i,j in zip(*np.nonzero(np.triu(nz))):
        s, m_e=Sigma_e[i,j],M_e[i,j]
        if s==0: B+=2*A[i,j]*m_e
        else: B+=A[i,j]*np.sqrt(s*m_e)/np.tanh(.5*np.sqrt(s/m_e))
    dr=max(dr,max(abs(Y[:n]-q)))
    assert max(dr,stat)<1.e-9
    assert B>=mean-1.e-9
    return second,second-mean**2+B**2,dr

graphs=[
 ("unit path", [(0,1,1),(1,2,1)], [.68,.11,.21], [.11,.12,.77], [10,18,26,34,42]),
 ("weighted cyclic",[(0,1,1),(1,3,1.1),(0,2,.65),(2,3,2),(1,2,.8)],
  [.52,.14,.19,.15],[.13,.11,.14,.62],[12,20,32,46,56]),
 ("weighted tree (counter-propagating routes)",
  [(0,2,5),(1,2,5),(2,3,1)],[.57,.07,.04,.32],[.07,.57,.04,.32],[12,20,28,36,44])]
for name,edges,p,q,Klist in graphs:
    n=len(p);A=np.zeros((n,n));p=np.array(p);q=np.array(q)
    for i,j,l in edges:A[i,j]=A[j,i]=l
    optimum, plan=transport(A,p,q)
    print(name,"W2^2",optimum,"number of routes",len(plan))
    print("K second-moment excess thermodynamic excess marginal error")
    for K in Klist:
        second,thermo,defect=pulses(A,p,q,K)
        assert second+1.e-8>=optimum and thermo+1.e-8>=second
        print(K,*['%.8g'%z for z in (second-optimum,thermo-optimum,defect)])


print("PASS: numerical diagnostics, not an official checker.")
