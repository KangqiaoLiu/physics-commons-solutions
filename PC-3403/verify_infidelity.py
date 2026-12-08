"""Independent Bloch-propagator verification of the sharp mean-infidelity formula."""
import json
from pathlib import Path
import numpy as np
from scipy.linalg import expm
from scipy.optimize import brentq

def D(t,gamma,a):
    delta=gamma-a
    return t*np.exp(-gamma*t) if delta==0 else (np.exp(-a*t)-np.exp(-gamma*t))/delta

def factor(t,gamma,kappa,g):
    a=gamma/2+2*kappa
    B=g*g/(a*gamma)*(-np.expm1(-gamma*t))-g*(1+g/a)*D(t,gamma,a)
    return np.exp(-gamma*t)+2*max(B,0), B

def exact(t,gamma,kappa,g,u,e):
    a=gamma/2+2*kappa
    # Affine equation in x,e, with constant coordinate 1.
    M=np.array([[-a,g*u,-g*u],[-g*u,-gamma,0.],[0.,0.,0.]])
    return float((expm(t*M)@np.array([u,e,1.]))[1]/e)

def main():
    rng=np.random.default_rng(8123403);max_viol=0.;max_error=0.;cases=0;limits=0
    for _ in range(1500):
        gamma=float(np.exp(rng.uniform(-1,1)));kappa=float(rng.uniform(0,2)*gamma)
        g=float(rng.uniform(0,3)*gamma);t=float(np.exp(rng.uniform(-4,3))/gamma)
        e=float(rng.uniform(1e-6,2));u=float(rng.uniform()*np.sqrt(e*(2-e)))
        q,B=factor(t,gamma,kappa,g);v=exact(t,gamma,kappa,g,u,e)
        max_viol=max(max_viol,v-q);assert v<=q+1e-10;cases+=1
        e=1e-9;u=np.sqrt(e*(2-e)) if B>0 else 0.
        v=exact(t,gamma,kappa,g,u,e);max_error=max(max_error,abs(v-q));assert abs(v-q)<5e-5;limits+=1
    rows=[]
    gamma=1.;kappa=.025;a=gamma/2+2*kappa;gc=np.sqrt(a*gamma/2)
    for g in [.2,float(gc),.8,1.5]:
        t0=None
        if g>gc:
            t0=brentq(lambda t:factor(t,gamma,kappa,g)[0]-1,1e-5,100.)
            assert factor(t0*.99,gamma,kappa,g)[0]<1<factor(t0*1.01,gamma,kappa,g)[0]
        rows.append({'g':g,'critical_period':t0,'q_at_1':factor(1,gamma,kappa,g)[0],'q_at_10':factor(10,gamma,kappa,g)[0]})
    # Include the removable singularity a=gamma.
    assert abs(D(.7,1.,1.)-.7*np.exp(-.7))<1e-14
    out={'random_physical_initial_states':cases,'sharpness_limit_cases':limits,'max_bound_violation':max_viol,'max_near_target_error':max_error,'critical_gain':float(gc),'examples':rows}
    Path(__file__).with_name('infidelity_verification.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out,indent=2))
if __name__=='__main__':main()
