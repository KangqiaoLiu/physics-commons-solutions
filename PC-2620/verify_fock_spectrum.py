"""Check exact many-body spectral construction on low particle-number blocks."""
import json
from pathlib import Path
from itertools import combinations
import numpy as np
from scipy import sparse
from scipy.linalg import eigvals
from verify import lattice, fock_annihilators

def build(k,h,jumps):
    m=len(k);d=1<<m
    a=fock_annihilators(m);ad=[x.getH() for x in a]
    h_many=sum(h[i,j]*(ad[i]@a[j]) for i,j in zip(*np.nonzero(h)))
    ls=[sum(row[i]*a[i] for i in np.flatnonzero(row)) for row in jumps]
    gs=[l.getH()@l for l in ls]
    K=-1j*h_many-sum(gs)/2
    return d,K,ls

def main():
    k,h,jumps,_=lattice(3);d,K,ls=build(k,h,jumps)
    lam,R=np.linalg.eig(k);vac=np.zeros(d,complex);vac[0]=1
    indices=[1<<i for i in range(9)]
    one=np.zeros((d,9),complex);one[indices]=R
    residual=0.;rate_counts={}
    # A p=q=1 dyad has a vacuum jump contribution; check the full generator.
    for i in range(9):
        for j in range(9):
            a,b=one[:,i],one[:,j];v=lam[i]+lam[j].conjugate();overlap=np.vdot(b,a)
            x=np.outer(a,b.conj())-overlap*np.outer(vac,vac.conj())
            y=np.outer(K@a,b.conj())+np.outer(a,(K@b).conj())
            for L in ls:y+=np.outer(L@a,(L@b).conj())
            residual=max(residual,float(np.max(np.abs(y-v*x))))
            rate=str(round(-v.real,8));rate_counts[rate]=rate_counts.get(rate,0)+1
    assert residual<1e-11 and rate_counts=={'2.0':9,'2.3':36,'2.6':36}
    # Exterior power of each pair of one-particle eigenvectors in the actual Fock basis.
    comb=list(combinations(range(9),2));two_indices=[(1<<i)|(1<<j) for i,j in comb]
    K2=K[two_indices,:][:,two_indices].toarray();wedge_error=0.
    for i,j in comb:
        v=np.array([R[a,i]*R[b,j]-R[b,i]*R[a,j] for a,b in comb]);wedge_error=max(wedge_error,float(np.max(abs(K2@v-(lam[i]+lam[j])*v))))
    assert wedge_error<1e-11
    # Independent complete-spectrum diagonalization for a three-orbital loss-only model.
    rng=np.random.default_rng(2620);h0=rng.normal(size=(3,3))+1j*rng.normal(size=(3,3));h0=(h0+h0.conj().T)/2
    J=rng.normal(size=(4,3))+1j*rng.normal(size=(4,3));k0=-1j*h0-J.conj().T@J/2
    d0,K0,L0=build(k0,h0,J);K0=K0.toarray();I=np.eye(d0)
    full=np.kron(I,K0)+np.kron(K0.conj(),I)+sum(np.kron(L.toarray().conj(),L.toarray()) for L in L0)
    l0=np.linalg.eigvals(k0);sums=np.array([sum(l0[j] for j in range(3) if mask>>j&1) for mask in range(8)])
    predicted=(sums[:,None]+sums[None,:].conj()).ravel();actual=eigvals(full)
    # Match algebraic multiplicities using the optimal assignment.
    from scipy.optimize import linear_sum_assignment
    dist=abs(actual[:,None]-predicted[None,:]);i,j=linear_sum_assignment(dist);err=float(dist[i,j].max());assert err<1e-10
    out={'actual_lattice_N':3,'full_Fock_dimension':d,'traceless_one_particle_dyads_checked':81,'decay_rate_multiplicities':rate_counts,'max_full_generator_eigenoperator_residual':residual,'two_particle_wedge_modes_checked':36,'max_wedge_residual':wedge_error,'toy_full_Liouvillian_eigenvalues_checked':64,'max_complete_spectrum_error':err}
    Path(__file__).with_name('fock_spectrum_verification.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out,indent=2))
if __name__=='__main__':main()
