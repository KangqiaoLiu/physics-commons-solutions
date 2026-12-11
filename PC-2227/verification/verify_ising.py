#!/usr/bin/env python3
"""Numerical tests of the separate tilted-field Ising partial result."""
import math
import itertools
import numpy as np

def orbit_basis(n):
    mask=(1<<n)-1
    assigned={}
    orbs=[]
    for b in range(1<<n):
        if b in assigned: continue
        o=[]; x=b
        while x not in assigned:
            assigned[x]=len(orbs); o.append(x)
            x=((x<<1)&mask)|(x>>(n-1))
        orbs.append(o)
    return orbs,assigned

def run(n,g):
    o,oi=orbit_basis(n); d0=len(o); mask=(1<<n)-1
    mat=np.zeros((d0,d0))
    M=np.zeros(d0)
    for i,orb in enumerate(o):
        s=orb[0]
        rot=((s<<1)&mask)|(s>>(n-1))
        mag=n-2*s.bit_count()
        M[i]=mag/n
        mat[i,i]=n-2*(s^rot).bit_count()-mag
        for j in range(n):
            other=oi[s^(1<<j)]
            mat[other,i]+=g*math.sqrt(len(orb)/len(o[other]))
    assert np.max(abs(mat-mat.T))<1e-12
    tr2=float(np.sum(mat**2))
    bound=(2+g*g)*n+(n-1)*(2+g)**2*n*n*2**(-n/2)
    assert tr2/d0<=bound+1e-10
    assert abs(float(np.linalg.norm(mat[:,0])**2)-g*g*n)<1e-12
    E,U=np.linalg.eigh(mat)
    inside=abs(E)<=n**(2/3); D=int(inside.sum())
    eps=bound/n**(4/3)
    assert D>=(1-eps)*d0
    if D==0:
        assert 1-g*g*n**(-1/3) <= 0
        print(f'V={n}, h=-1 g={g:g}, D0={d0}, D=0; finite-volume nonemptiness not guaranteed')
        return
    W=float(np.sum(abs(U[0,inside])**2))
    assert W>0 and W+1e-10>=1-g*g*n**(-1/3)
    Mdiag=(U**2).T@M
    m=float(np.mean(Mdiag[inside]))
    assert abs(m)<=math.sqrt(2*math.log(2**n/D)/n)+1e-10
    # Compress M within approximate energy eigenspaces: a separate basis test.
    bins=[]
    for i in np.nonzero(inside)[0]:
        if not bins or abs(E[i]-E[bins[-1][0]])>1e-9:
            bins.append([i])
        else: bins[-1].append(i)
    weights=[np.sum(abs(U[0,b])**2)/W for b in bins]
    D_eff=1/np.sum(np.square(weights))
    Mnew=[]
    for b in bins:
        Q=U[:,b]; Mnew.extend(np.linalg.eigvalsh(Q.T@(M[:,None]*Q)))
    rare=np.count_nonzero(abs(np.array(Mnew)-m)>=.25)
    delta=.25-abs(m)
    if delta>0:
        rate=((1+delta)*math.log1p(delta)+(1-delta)*math.log1p(-delta))/2
        assert rare/D<=2*2**n/D*math.exp(-n*rate)+1e-12
    print(f'V={n}, h=-1 g={g:g}, D0={d0}, D={D}, W={W:.6g}, m={m:.6g}, rare(block basis)={rare}, D_eff={D_eff:.6g}, log(D/D_eff)/V={math.log(D/D_eff)/n:.6g}')

if __name__=='__main__':
    for g,n in itertools.product((1.,3.,8.),(5,7,9,11,13)): run(n,g)
    print('All finite-size Ising checks passed. Approximate diagonalization: no asymptotic claim and no Lean verdict.')
