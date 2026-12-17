#!/usr/bin/env python3
"""Check the equilibrium estimates on exact first-moment harmonic reductions.

This checks algebra, boundary indexing, constants, and finite-eta versions.
It is not a simulation or proof of the quartic hydrodynamic limit.
"""
from itertools import product
import numpy as np


def harmonic_susceptibility(n, pin, spring, gamma, z):
    h = np.full(n, pin + 2*spring, dtype=complex)
    h[[0, -1]] = pin + spring
    M = h + z*(z + 2*gamma)
    # continued fraction for first diagonal element via exact block elimination
    d = M[-1]
    for j in range(n - 2, -1, -1):
        d = M[j] - spring*spring/d
    return z/d


def matrix_response(n, pin, spring, gamma, z):
    h = np.full(n, pin + 2*spring)
    h[[0, -1]] = pin + spring
    K = np.diag(h)-spring*np.diag(np.ones(n-1),1)-spring*np.diag(np.ones(n-1),-1)
    U,Uv=np.linalg.eigh(K)
    return np.sum(abs(Uv[0,:])**2*z/(z*(z+2*gamma)+U))


def bounds(pin, spring, gamma, z):
    eta = z.real
    # Gibbs normalized by temperature; for the harmonic free-end position force,
    # Var(Ap_0)/T = K_00 by integration by parts.
    g2 = abs(z.conjugate()+2*gamma+(pin+spring)/z.conjugate())**2+spring**2/abs(z)**2
    lo = (eta+2*gamma)/g2
    hi = 1/(eta+2*gamma)
    lead = np.sqrt(eta+2*gamma+eta*(pin+spring)/abs(z)**2)/abs(z+2*gamma)
    err = np.hypot(pin+spring,spring)/(np.sqrt(eta+2*gamma)*abs(z)*abs(z+2*gamma))
    return lo,hi,lead,err


if __name__ == "__main__":
    nchecks=0
    mindelta=1.0
    maxroute=0.
    for n,pin,spring,gamma,eta,omega in product(
        (2,3,11,26), (.15,1.,4.), (.12,1.,2.), (.03,.35,2.),
        (0.,1e-5,.25), np.geomspace(.025,180.,43)
    ):
        z=eta+1j*omega
        h=harmonic_susceptibility(n,pin,spring,gamma,z)
        h2=matrix_response(n,pin,spring,gamma,z)
        lo,hi,lead,err=bounds(pin,spring,gamma,z)
        slack=min(h.real-lo,hi-h.real, err-abs(np.sqrt(h.real)-lead))
        assert slack >= -2e-12,(n,z,slack,h,lo,hi)
        routeerr=abs(h-h2)/max(1.,abs(h),abs(h2))
        assert routeerr<1e-11,(n,z,h,h2)
        maxroute=max(maxroute,routeerr)
        mindelta=min(mindelta,slack)
        nchecks+=1
    print(f'{nchecks} cases; minimum bound slack {mindelta:.9g}; largest scaled disagreement of spectral and continued-fraction routes {maxroute:.9g}.')
    for g in (.03,.35,2.):
        for w in (50.,100.,500.,2500.):
            h=harmonic_susceptibility(26,1.,1.,g,1j*w)
            print(f'gamma={g:.2f} omega={w:7g} scaled={w*w*h.real:.10f}, expected limit={2*g:.10f}')
    print('PASS: finite harmonic baseline and Abel inequalities; no quartic stationary calculation.')
