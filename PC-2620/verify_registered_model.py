#!/usr/bin/env python3
"""Independent checks of the explicit all-size lattice, not the registered Lean checker."""
import json
from fractions import Fraction as F
from pathlib import Path
import numpy as np
from scipy.linalg import expm

ROOT = Path(__file__).resolve().parent
ATOL = 2e-11
errors = {}
counts = {}
def check(name, condition):
    assert bool(condition), name
    counts[name] = counts.get(name, 0) + 1

def close(name, a, b, tol=ATOL):
    err = float(np.max(np.abs(np.asarray(a) - np.asarray(b))))
    errors[name] = max(errors.get(name, 0.0), err)
    check(name, err <= tol)

def exact_constants():
    h = F(3,160); ell = F(1,4)
    forward = h+ell**2/2; backward = -h+ell**2/2
    assert forward == F(1,20) and backward == F(1,80)
    assert F(1,2)*forward == backward/F(1,2) == F(1,40)
    assert (1+2*ell**2)/2 == F(9,16)
    assert (F(3,2)**2+2*ell**2)/2 == F(19,16)
    width = F(1,10); offset = F(5,16)
    assert 2*(offset-width) == F(17,40) > 2*F(1,5)
    assert offset-2*width == F(9,80)
    assert F(9,8)-width == F(41,40)
    q=F(1,2); r=F(1,2); z=r*r/q
    assert (1+z)/(1-z)**3/(1-z)==24 < 32
    return dict(horizontal_forward=str(forward),horizontal_backward=str(backward),
                uniform_population_gap=str(2*(offset-width)),
                uniform_covariance_gap=str(offset-2*width),
                chosen_delta='1/5',corner_tail_constant=32)

def data(N):
    # Coordinates use A sites first in each column, then B sites.
    T=np.zeros((N,N-1)); j=np.arange(N-1);T[j,j]=1;T[j+1,j]=2
    P=np.diag(np.ones(N-1),1)+np.diag(np.ones(N-1),-1)
    Kx=P.astype(complex)/40
    Ky=np.block([[-9/16*np.eye(N),-1j*T],[-1j*T.T,-19/16*np.eye(N-1)]])
    theta=np.arange(1,N+1)*np.pi/(N+1)
    X=np.sqrt(2/(N+1))*np.sin(np.outer(np.arange(1,N+1),theta))
    mu=np.cos(theta)/20
    Z=np.sum(4.0**(-np.arange(N))); v0=np.r_[(-.5)**np.arange(N)/np.sqrt(Z),np.zeros(N-1)]
    cols=[v0]; rows=[v0]; lamb=[-9/16+0j]; ortho=[v0]
    for l in range(1,N):
        b=np.sqrt(2/N)*np.sin(np.arange(1,N)*l*np.pi/N)
        s=np.sqrt(5+4*np.cos(l*np.pi/N)); a=T@b/s
        w=np.sqrt(s*s-(5/16)**2); z=np.array([(5/16-1j*w)/(1j*s),(5/16+1j*w)/(1j*s)])
        U=np.stack([np.r_[a,np.zeros(N-1)],np.r_[np.zeros(N),b]],axis=1)
        Q=np.array([[1,1],z])/np.sqrt(2)
        Qi=np.sqrt(2)/(z[1]-z[0])*np.array([[z[1],-1],[-z[0],1]])
        cols.extend((U@Q).T);rows.extend(Qi@U.T);lamb.extend([-7/8+1j*w,-7/8-1j*w]);ortho.extend(U.T)
    Y=np.array(cols).T; Yi=np.array(rows); ly=np.array(lamb); U=np.array(ortho).T
    return P,T,Kx,Ky,X,mu,Y,Yi,ly,U,Z

def assemble(N):
    sites=[(x,y,a) for x in range(N) for a in range(2) for y in range(N-a)]
    idx={p:i for i,p in enumerate(sites)}; m=len(sites)
    H=np.zeros((m,m),complex); L=[]
    for x,y,a in sites:
        p=idx[x,y,a]
        if (x+1,y,a) in idx:
            q=idx[x+1,y,a]; H[p,q]=3j/160; H[q,p]=-3j/160
        if a==1:
            for dy,val in [(0,1),(1,2)]:
                q=idx[x,y+dy,0]; H[q,p]=H[p,q]=val
    for a in range(2):
        for x in range(-1,N+1):
            for y in range(-1,N+1):
                for bond in (False,True):
                    l=np.zeros(m,complex)
                    if (x,y,a) in idx: l[idx[x,y,a]]=1/4 if bond else 1+a/2
                    if bond and (x+1,y,a) in idx: l[idx[x+1,y,a]]=-1/4
                    if np.any(l): L.append(l)
    L=np.array(L);G=L.conj().T@L
    return sites,H,L,G,-1j*H-G/2

def verify_size(N):
    P,T,Kx,Ky,X,mu,Y,Yi,ly,U,Z=data(N)
    m=2*N-1; dx=2.0**(-np.arange(N))
    close('horizontal_orthonormality', X.T@X,np.eye(N));close('horizontal_eigen_equation',Kx@X,X*mu)
    close('vertical_orthonormal_basis', U.T@U,np.eye(m));close('vertical_eigen_equation',Ky@Y,Y*ly)
    close('vertical_left_inverse',Yi@Y,np.eye(m));close('vertical_right_inverse',Y@Yi,np.eye(m))
    close('vertical_column_norms',np.sum(abs(Y)**2,axis=0),np.ones(m))
    lam=mu[:,None]+ly[None,:];rates=-2*lam.real
    check('unique_slowest_mode',np.argmin(rates)==0 and np.sum(rates==rates[0,0])==1)
    check('population_gap',rates[:,1:].min()-rates[:,0].max()>17/40)
    check('covariance_gap',(-lam[:,1:].real).min()+(-lam[:,0].real).min()-2*(-lam[:,0].real).max()>9/80)
    check('positive_target_rate',rates[0,0]>41/40)
    close('target_rate',rates[0,0],9/8-np.cos(np.pi/(N+1))/10)
    check('reciprocal_x_marginals',(abs(X)**2).max()<=32/N)
    ym=abs(Y[:N,:])**2; ym[:-1]+=abs(Y[N:,:])**2
    check('reciprocal_bulk_y_marginals',ym[:,1:].max()<=32/N)
    q=.5
    for l in range(N):
        check('reciprocal_edge_y_tail',ym[l:,0].sum()<=32*q**l)
    physical=abs(dx[:,None]*X)**2;physical/=physical.sum(axis=0)
    for k in range(N):
        mass=np.outer(physical[:,k],ym[:,0])
        indices=np.arange(N)[:,None]+np.arange(N)[None,:]
        for l in range(2*N-1):
            check('physical_corner_tail',mass[indices>=l].sum()<=32*q**l)
    beta=X[0,0]**2*Y[0,0]*Yi[0,0]
    close('positive_target_overlap',beta,2*np.sin(np.pi/(N+1))**2/((N+1)*Z))
    check('nonzero_target_overlap',beta.real>0)
    # Compute the rescaled amplitude directly, avoiding late-time underflow.
    gap=(mu[0]-mu[1]);t=40/gap
    hor=np.sum(X[0]**2*np.exp((mu-mu[0])*t))
    ver=np.sum(Y[0]*Yi[:,0]*np.exp((ly-ly[0])*t))
    ratio=abs(hor*ver/beta)**2
    close('normalized_long_time_occupation',ratio,1,1e-10)
    # Direct independent construction from padded jump anchors for small N.
    if N<=6:
        sites,H,L,G,K=assemble(N);mfull=len(sites)
        Kxnr=dx[:,None]*Kx/dx[None,:]
        close('Hamiltonian_Hermitian',H,H.conj().T)
        close('explicit_loss_drift',K,np.kron(Kxnr,np.eye(m))+np.kron(np.eye(N),Ky))
        check('loss_Gram_positive_lower_bound',np.linalg.eigvalsh(G).min()>=1-ATOL)
        gauge=np.repeat(dx,m); reciprocal=K/gauge[:,None]*gauge[None,:]
        close('gauge_complex_symmetry',reciprocal,reciprocal.T)
        V=np.kron(dx[:,None]*X,Y);W=np.kron(X.T/dx[None,:],Yi)
        close('full_inverse_VW',V@W,np.eye(mfull));close('full_inverse_WV',W@V,np.eye(mfull))
        close('full_eigen_equation',K@V,V*lam.ravel())
        close('vacuum_and_excitation_generator',K+K.conj().T,-G)
        e=np.eye(mfull)[:,0];Hsec=np.zeros((mfull+1,mfull+1),complex);Hsec[1:,1:]=H
        for t in (0.,.1,1.,5.):
            u=V@(np.exp(lam.ravel()*t)*W[:,0]);du=K@u
            close('amplitude_against_matrix_exponential',u,expm(K*t)@e)
            check('physical_trajectory_norm',np.vdot(u,u).real<=np.exp(-t)+ATOL)
            rho=np.zeros_like(Hsec);rho[0,0]=1-np.vdot(u,u);rho[1:,1:]=np.outer(u,u.conj())
            drho=np.zeros_like(rho);drho[0,0]=-2*np.vdot(u,du).real;drho[1:,1:]=np.outer(du,u.conj())+np.outer(u,du.conj())
            rhs=-1j*(Hsec@rho-rho@Hsec)
            # Direct entrywise Lindblad evaluation using the full jump matrices' nonzero blocks.
            # J rho J† has only its vacuum entry; J†J acts only on the excitation block.
            for l in L:
                gram=np.outer(l.conj(),l)
                rhs[0,0]+=l@rho[1:,1:]@l.conj()
                rhs[1:,1:]-=(gram@rho[1:,1:]+rho[1:,1:]@gram)/2
            close('full_lindblad_derivative',rhs,drho)
        close('initial_amplitude',V@W[:,0],e)
    return dict(N=N,sites=N*(2*N-1),target_rate=float(rates[0,0]),
                population_gap=float(rates[:,1:].min()-rates[:,0].max()),
                target_occupation_weight=float(abs(beta)**2),long_time_test_time=float(t if N>6 else 40/gap))

def main():
    exact=exact_constants();sizes=[2,3,4,5,6,8,16,32,64]
    results=[verify_size(n) for n in sizes]
    output=dict(exact_rational_constants=exact,sizes=results,assertions=counts,max_abs_residuals=errors,
                verification='Independent rational parameter checks and floating-point finite-size checks; not Lean verification.')
    txt=json.dumps(output,indent=2)+'\n';(ROOT/'registered_model_verification.json').write_text(txt);print(txt,end='')
if __name__=='__main__':main()
