"""PC-385 algebra and finite-protocol diagnostics. No theorem-prover involved."""
from datetime import datetime, timezone
from fractions import Fraction
from itertools import product
from math import ceil, comb, floor, isfinite, log, sqrt
import platform
import numpy as np
import scipy
from scipy.special import logsumexp
from scipy.stats import binom
import mpmath as mp
import sympy as sp

def exact_algebra():
    eta,b,n,t,p,x=sp.symbols('eta B N t p x', positive=True)
    M0=sp.diag(b+t,n+1-t)
    # Treat the anomalous moment as an independent symbol and substitute its square.
    z=sp.symbols('z',real=True)
    M1=sp.Matrix([[b+eta*n+t,z],[z,n+1-t]])
    dd=sp.expand(M1.det()-M0.det()).subs(z**2,eta*n*(n+1))
    assert sp.simplify(dd+eta*n*t)==0
    a=(1-eta)*n+eta*p
    Dc=(a+t)*(p+1-t)-eta*p*(p+1)
    assert sp.simplify(Dc.subs(t,0)-(1-eta)*n*(p+1))==0
    assert sp.simplify(Dc.subs(t,1)-(1-eta)*(n+1)*p)==0
    h=1/x-x+2*sp.log(x)
    assert sp.simplify(h.subs(x,1/x)+h)==0
    assert sp.simplify(sp.diff(h,x)+(x-1)**2/x**2)==0
    print('exact symbolic checks: forward determinant difference; two complement endpoints; h inverse symmetry and derivative')

def directional_divergence(B,N,eta):
    a=B+eta*N
    s=a+N+1
    d=mp.sqrt(s*s-4*eta*N*(N+1))
    u=(d+a-N-1)/2
    v=(d+N-a-1)/2
    assert u>0 and v>0
    g=lambda x: mp.log1p(x)+x*mp.log1p(1/x)
    l=lambda x: mp.log1p(1/x)
    A=(B+N+1)*(s-d)/(2*d)
    DD=g(B)+g(N)-g(u)-g(v)
    fp=DD+eta*N*l(B)
    rp=-DD+(B+A-u)*l(u)+(N+A-v)*l(v)
    def detratio(t):
        return 1 - eta*N*t/((B+t)*(N+1-t))
    def integrand(t):
        ratio=detratio(t)
        delta=eta*N/(B+t)
        root=mp.sqrt(delta**2+4*eta*N*(N+1)/((B+t)*(N+1-t)))
        lp=(2+delta+root)/2
        lm=ratio/lp
        # Independent eigenvalue implementation of the logdet Bregman divergences.
        assert lp>=1 and 0<lm<=1 and lp*lm<1+mp.eps*16
        term=lambda k:k-1-mp.log(k)
        return mp.matrix([term(lp)+term(lm),term(1/lp)+term(1/lm)])
    f,r=[mp.quad(lambda t: integrand(t)[i],[0,mp.mpf('0.0001'),mp.mpf('0.1'),mp.mpf('0.9'),mp.mpf('0.9999'),1]) for i in range(2)]
    ceiling=-N*mp.log1p(-eta/(B+1))
    err=max(abs(fp-f),abs(rp-r))
    assert 0 < ceiling < eta*N*l(B) < fp < rp
    assert err<mp.mpf('1e-35')
    print('Gaussian',*(mp.nstr(x,10) for x in (B,N,eta,ceiling,fp,rp,err)))

def exact_fock():
    # The analytic proof needs only the support property of the amplifier output.
    # Independently convolve its negative-binomial photon law with binomial loss.
    Q=Fraction
    tests=0
    for b,eta,k in product((Q(1,10),Q(1,2),Q(3)),(Q(1,5),Q(3,5),Q(9,10)),(1,4,18,72)):
        G=1+b
        lam=eta/G
        cutoff=ceil(lam*k/2)
        absent_tail=(b/G)**cutoff
        loss_lower=sum(Q(comb(k,j))*(lam**j)*(1-lam)**(k-j) for j in range(cutoff))
        # The strict finite sum is exact, no truncation of a needed tail.
        present_lower=sum(Q(comb(k,j))*(lam**j)*(1-lam)**(k-j)
               *sum(Q(comb(y,j))/G**(j+1)*(b/G)**(y-j) for y in range(j,cutoff))
               for j in range(cutoff))
        assert 0 < absent_tail < 1 and 0 < present_lower <= loss_lower <= 1
        tests+=1
    print('exact rational last-slot count check:',tests,'combinations')

def branch_test():
    # Only an illustrative exact-in-model classical confirmation instance.
    # It is not a simulation of the optimal quantum test.
    b,N,eta=.1,.75,.6
    lam=eta/(1+b)
    p0=1/(1+b)
    p1=(1-min(1,N)*lam)/(1+b)
    threshold=(p0+p1)/2
    priors=(p0,p1)
    choosen_rate=.01
    cstar=lam*min(log(1+1/b)/2,1/8)
    K=2.
    for n in (2000,8000,32000,128000,512000):
        s=ceil(sqrt(n)); L=n-s-1
        slot=ceil(K*n)
        pivot=ceil(s*threshold)
        # Guess 0 if number of zero outcomes >= pivot, otherwise guess 1.
        log_wrong=(binom.logcdf(pivot-1,s,p0),binom.logsf(pivot-1,s,p1))
        log_erasure=[]
        for true in (0,1):
            e=[]
            for guess in (0,1):
                # Confirm when log likelihood of the indicated guess >= L*r.
                a=log(priors[guess]/priors[1-guess])
                z=log((1-priors[guess])/(1-priors[1-guess]))
                cut=(choosen_rate-z)*L/(a-z)
                rej=(binom.logcdf(ceil(cut)-1,L,priors[true]) if a>z else
                     binom.logsf(floor(cut),L,priors[true]))
                log_guessed=(np.log1p(-np.exp(log_wrong[true])) if true==guess else log_wrong[true])
                e.append(log_guessed+rej)
            le=logsumexp(e)
            log_erasure.append(le)
        means=[np.exp(log(slot)+le) for le in log_erasure]
        print('classical illustration',n,'last slot means',*(f'{m:.8g}' for m in means),'conditional tail rate lower bound',cstar*K)
        if n==512000: assert max(means)<N
    print('No finite-n budget asserted at small lengths; the admissible fallback there is vacuum.')

if __name__=='__main__':
    print(datetime.now(timezone.utc).isoformat())
    print('Python',platform.python_version(),'mpmath',mp.__version__,'sympy',sp.__version__,'scipy',scipy.__version__)
    exact_algebra()
    mp.mp.dps=72
    print('B N eta parallel_upper forward reverse max_abs_difference')
    for b,n,e in (('.01','0.00390625','.25'),('.000001','3','.99999'),('10000','1000','.00001'),
                   ('1e-10','1e-8','0.5'),('1e4','1e-8','0.3'),('1','3','0.9999999')):
        directional_divergence(mp.mpf(b),mp.mpf(n),mp.mpf(e))
    exact_fock()
    branch_test()
    print('PASS. Only symbolic/finite diagnostics, not a machine verification of the theorem.')
    print(datetime.now(timezone.utc).isoformat())
