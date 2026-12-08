"""Check the qubit generator and evaluate the finite-bin quantum instrument."""
import json
from pathlib import Path
import numpy as np
from scipy.linalg import expm
from scipy.special import roots_legendre
from scipy.optimize import brentq
import scipy
import sys

I=np.eye(2,dtype=complex);X=np.array([[0,1],[1,0]],complex);Y=np.array([[0,-1j],[1j,0]],complex);Z=np.diag([1.,-1.]).astype(complex); P=np.array([X,Y,Z]); lower=np.array([[0,1],[0,0]],complex)

def vec(r):return r.ravel(order='F')
def unvec(r):return r.reshape(2,2,order='F')
def dissipator(a):
    b=a.conj().T@a
    return np.kron(a.conj(),a)-.5*(np.kron(I,b)+np.kron(b.T,I))

def instrument(r,dt,gamma,kappa,g,n):
    rho=(I+np.einsum('i,ijk->jk',r,P))/2
    H=g*(r[1]*X-r[0]*Y)/2
    L=-1j*(np.kron(I,H)-np.kron(H.T,I))+dissipator(np.sqrt(gamma)*lower)+dissipator(np.sqrt(kappa)*Z)
    M=np.sqrt(kappa)*(np.kron(I,Z)+np.kron(Z.T,I))
    # Inverse characteristic function on an evenly spaced record grid.
    halfwidth=12*np.sqrt(dt)+2*np.sqrt(kappa)*dt
    dy=2*halfwidth/n; k=2*np.pi*np.fft.fftfreq(n,d=dy)
    phi=np.array([np.exp(-dt*xi*xi/2)*(expm(dt*(L+1j*xi*M))@vec(rho)) for xi in k])
    R=np.fft.fftshift(np.fft.fft(phi,axis=0),axes=0)/(n*dy)
    mats=R.reshape(n,2,2).transpose(0,2,1)
    hermiticity=float(np.max(abs(mats-mats.conj().transpose(0,2,1))))
    mats=(mats+mats.conj().transpose(0,2,1))/2
    p=np.trace(mats,axis1=1,axis2=2).real
    average=np.sum(mats,axis=0)*dy; unc=unvec(expm(dt*L)@vec(rho))
    mask=p>1e-13/np.sqrt(dt)
    # Compute the unnormalized displacement directly to avoid subtracting
    # nearly equal normalized populations close to the target.
    N=np.einsum('aij,kji->ka',P,mats[mask]).real
    N[:,2]=-2*mats[mask,1,1].real
    avg=float(np.sum(np.sum(N*N,axis=1)/p[mask])*dy)
    return dict(expected_V=avg,normalization=float(np.sum(p)*dy),unconditional_error=float(np.max(abs(average-unc))),hermiticity_error=hermiticity,min_record_density=float(p.min()),min_eigenvalue=float(np.linalg.eigvalsh(mats).min()))

def constants(gamma,kappa,g):
    a=gamma/2+2*kappa
    lam=min(gamma+2*g,2*gamma-16*kappa)
    K=max((a-2*g)**2/(4*gamma)+g,(a+2*g)**2/(4*gamma)-g)
    return a,lam,K

def global_bound(dt,gamma,kappa,g):
    a,lam,K=constants(gamma,kappa,g)
    return np.exp(-lam*dt)+2*g*K/lam**2*(lam*dt+np.expm1(-lam*dt))

def local_factors(dt,gamma,kappa,g,n=80):
    a,lam,K=constants(gamma,kappa,g); mu2=4*kappa
    nodes,weights=roots_legendre(n); s=(nodes+1)*dt/2; w=weights*dt/2
    J=np.dot(w,np.exp((-a+mu2)*s))
    JJ=np.einsum('i,j,ij->',w,w,np.exp(-a*(s[:,None]+s[None,:])+mu2*s[:,None]*s[None,:]/dt))
    rp=np.exp(-gamma*dt)-2*g*np.exp(-a*dt)*J+g*g*JJ
    rz=np.exp(-(2*gamma-16*kappa)*dt)
    return float(rp),float(rz)

def main():
    gamma=1.;kappa=.025;T=.25;alpha=gamma
    rng=np.random.default_rng(3403)
    r=rng.normal(size=(10000,3));r*=rng.random((len(r),1))**(1/3)/np.linalg.norm(r,axis=1)[:,None]
    x,y,z=r.T;V=x*x+y*y+(1-z)**2
    reports=[]; rows=[]; local=[]
    for g in [.2,.8,1.5]:
        a,lam,K=constants(gamma,kappa,g)
        L=gamma+g;B=g;S=4*np.sqrt(kappa)
        A=2*L+alpha+S*S+B*B/alpha;D=4*T*(L*L*np.exp(A*T)+B*B)+2*S*S*np.exp(A*T)
        C=4*B/3*np.sqrt(np.exp(A*T)*D)
        general_max=min(T,(lam/(2*C*np.exp(lam*T)))**2)
        explicit=lam/(2*g*K)
        root=brentq(lambda t:global_bound(t,gamma,kappa,g)-1,1e-7,2*explicit+2/lam)
        half=brentq(lambda t:global_bound(t,gamma,kappa,g)-np.exp(-lam*t/2),1e-7,root)
        obstruction=float(np.log((g+a)/(g-a))/a) if g>a else None
        local_crossing=brentq(lambda t:local_factors(t,gamma,kappa,g)[0]-1,1e-7,obstruction*1.01) if obstruction else None
        drift=-(gamma+2*g)*(x*x+y*y)-2*gamma*(1-z)**2-4*kappa*(1-z*z)*(x*x+y*y)+4*kappa*(1-z*z)**2
        assert np.max(drift+lam*V)<1e-12
        # Independent polynomial checks of the held-control mismatch and its generator bound.
        p0=rng.uniform(0,1,len(V)); p=x
        mismatch=-(2*a-4*kappa*z*z)*p*p+(a-2*g*z)*p0*p+g*z*p0*p0
        assert np.max(mismatch-K*p0*p0)<1e-12
        reports.append(dict(gain=g,nominal_rate=lam,a=a,K=K,general_sufficient_period=general_max,explicit_qubit_sufficient_period=explicit,global_bound_positive_root=root,global_bound_half_rate_root=half,analytic_one_step_obstruction=obstruction,numerical_transverse_crossing=local_crossing))
        # Include bins well beyond the small-bin regime, including a bin for
        # which the local contraction factor exceeds one at high gain.
        durations=[.05,.25,min(.8*explicit,2.),.95*root]
        if obstruction:durations.append(1.1*obstruction)
        for dt in durations:
            for r0 in [np.array([.6,.3,.2]),np.array([.7,0.,.7]),np.array([0.,0.,-1.]),np.array([.08,-.12,.97])]:
                v0=np.sum((r0-[0,0,1])**2)
                u=instrument(r0,dt,gamma,kappa,g,256); v=instrument(r0,dt,gamma,kappa,g,512)
                err=abs(u['expected_V']-v['expected_V']); q=global_bound(dt,gamma,kappa,g)
                assert err<1e-9 and abs(v['normalization']-1)<1e-10 and v['unconditional_error']<1e-10 and v['min_eigenvalue']>-1e-10
                assert v['expected_V']<=q*v0+1e-10
                rows.append(dict(gain=g,initial=r0.tolist(),sampling_period=dt,initial_V=float(v0),bound=float(q*v0),refinement_difference=err,**v))
        for dt in [.05,.25,1.,2.,4.]:
            rp,rz=local_factors(dt,gamma,kappa,g,80);rp2,rz2=local_factors(dt,gamma,kappa,g,160)
            assert abs(rp-rp2)<1e-11
            for direction,expected in [('transverse',rp),('longitudinal',rz)]:
                for eps in [1e-3,1e-4]:
                    r0=np.array([eps,0,np.sqrt(1-eps**2)]) if direction=='transverse' else np.array([0.,0.,1-eps])
                    v0=np.sum((r0-[0,0,1])**2)
                    u=instrument(r0,dt,gamma,kappa,g,256);v=instrument(r0,dt,gamma,kappa,g,512)
                    ratio=v['expected_V']/v0; error=abs(ratio-expected); refine=abs(u['expected_V']-v['expected_V'])/v0
                    assert refine<2e-6
                    if eps==1e-4:assert error<.003, (g,dt,direction,ratio,expected,error)
                    local.append(dict(gain=g,sampling_period=dt,direction=direction,epsilon=eps,predicted_factor=expected,computed_factor=ratio,absolute_error=error,refinement_difference=refine))
    out=dict(python=sys.version.split()[0],numpy=np.__version__,scipy=scipy.__version__,gamma=gamma,kappa=kappa,T=T,nominal_generator_checks=30000,held_generator_checks=30000,parameters=reports,global_instrument_checks=rows,local_instrument_checks=local)
    Path(__file__).with_name('verification.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(dict(parameters=reports,global_cases=len(rows),local_cases=len(local),max_global_refinement=max(v['refinement_difference'] for v in rows),max_normalization_error=max(abs(v['normalization']-1) for v in rows),max_unconditional_error=max(v['unconditional_error'] for v in rows),max_local_refinement=max(v['refinement_difference'] for v in local),max_local_error_at_1e_4=max(v['absolute_error'] for v in local if v['epsilon']==1e-4)),indent=2))
if __name__=='__main__':main()
