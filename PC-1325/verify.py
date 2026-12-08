"""Exact rational checks of the polynomial certificate and BCC upper bound."""
from fractions import Fraction as Q
from math import comb, factorial, isqrt
from itertools import product
from collections import Counter
from pathlib import Path
import json

def bernstein(a,D):
    return [sum(a[i]*Q(comb(k,i),comb(D,i)) for i in range(min(k,len(a)-1)+1)) for k in range(D+1)]

def H_coeff(j,l,step=2):
    n=2*j;D=n+2;a=[Q(0)]*(D+1)
    for p in range(j):
        A=n-2*p-l
        if A<=0:continue
        c=Q(6*(-1)**p*comb(n,p),2**(n-1)*factorial(n+2))
        for k in range(D+1):a[k]+=c*comb(D,k)*A**(D-k)*(-step)**k
    return a

def expectation(j):
    n=2*j
    return sum(Q(2*(-1)**p*comb(n,p)*(n-2*p)**(n+1),2**(n-1)*factorial(n+1)) for p in range(j))

def arctan_bounds(x,N=50):
    v=sum((-1)**j*x**(2*j+1)/ (2*j+1) for j in range(N))
    w=v+(-1)**N*x**(2*N+1)/(2*N+1)
    return min(v,w),max(v,w)

def pi_bounds():
    a,b=arctan_bounds(Q(1,5));c,d=arctan_bounds(Q(1,239))
    L,U=Q(3141592653589793238,10**18),Q(3141592653589793239,10**18)
    assert L<16*a-4*d and 16*b-4*c<U
    return L,U

def exp_upper(x,N=180):
    # Even degree Taylor polynomial for e^-x, with a negative Lagrange remainder.
    assert N%2==0 and x>=0
    term=v=Q(1)
    for j in range(1,N+1):term*=-x/j;v+=term
    return v

def integrated_exp_upper(x,N=180):
    assert N%2==0 and x>=0
    term=v=Q(1)
    for j in range(1,N+1):term*=-x/j;v+=term/(2*j+1)
    return v

def sqrt_lower(x):
    scale=10**18
    return Q(isqrt(x.numerator*scale**2//x.denominator),scale)

def bcc_upper(pL,pU):
    # The conventional cubic BCC cell has side a=2^(1/3), two points.
    aL,aU=Q(1259921049894873164,10**18),Q(1259921049894873165,10**18)
    assert aL**3<2<aU**3
    assert sum(Q(3)**j/factorial(j) for j in range(12))>20
    K=3;pts=list(product(range(-K,K+1),repeat=3))
    # Integer and shifted simple-cubic sums in the direct-space Ewald part.
    direct=Counter(sum((Q(h)+shift)**2 for h in v) for shift in [Q(0),Q(1,2)] for v in pts)
    gsum=Q(0)
    for s,m in direct.items():
        if s==0:g=Q(1)
        elif s<=7:
            # g(s)=exp(-pi*s)-pi*sqrt(s)+2*pi*s*int_0^1 exp(-pi*s*t^2) dt.
            g=exp_upper(pL*s)-pL*sqrt_lower(s)+2*pU*s*integrated_exp_upper(pL*s)
        else:g=Q(1,20**int(s))
        assert g>=0
        gsum+=m*g
    # For k=||h||_infty>=4, shell size 24k^2+2 and shifted length >=k-1/2.
    # e^-pi(k-1/2)^2 < 20^-floor((k-1/2)^2); this bound decreases by a factor <1/2 each shell, including its multiplicity.
    gsum+=4*Q(24*16+2,20**12)
    rec=Counter(sum(h*h for h in v) for v in pts if any(v) and sum(v)%2==0)
    rs=Q(0)
    for s,m in rec.items():
        if s<=10:e=exp_upper(pL*s)
        else:e=Q(1,20**s)
        rs+=m*e*(1+pU*s)/s**2
    # Tail: (1+pi*s)/s^2<5, s>=||h||_infty^2, all integer shells beyond K.
    rs+=10*Q(24*16+2,20**16)
    return aU*gsum-aL/2+aU**4*rs/(2*pL**2)

def main():
    base=Path(__file__).parent;cert=json.loads((base/'certificate.json').read_text());c=[Q(v) for v in cert['coefficients']];a=Q(cert['scale']);J=len(c);D=2*J+2
    assert sum(c)==-1 and sum(j*v for j,v in enumerate(c,1))==0
    fourier=bernstein([Q(0)]+[-v for v in c],J);assert min(fourier)>=0
    real=[]
    sub=cert.get('real_subdivisions',1); assert sub>=1 and cert.get('fourier_subdivisions',1)==1
    for l in range(J*sub):
        pol=[Q(0)]*(D+1)
        for j,v in enumerate(c,1):
            for k,w in enumerate(H_coeff(j,Q(2*l,sub),Q(2,sub))):pol[k]+=v*w
        b=bernstein(pol,D);assert min(b)>=0;real+=b
    A=-sum(v*expectation(j) for j,v in enumerate(c,1));C=sum(v*comb(j,2) for j,v in enumerate(c,1));assert A>0 and C>0
    pL,pU=pi_bounds();lower=pL*a*A-8*pU**2*a**4*C/9;upper=bcc_upper(pL,pU)
    assert lower>Q(80005,100000) and upper<Q(80865104,100000000)
    assert lower/upper>Q(98936,100000)
    out={'degree':J,'real_subdivisions':sub,'scale':str(a),'fourier_Bernstein_coefficients_checked':len(fourier),'real_space_Bernstein_coefficients_checked':len(real),'A':str(A),'C':str(C),'certified_lower_bound_decimal_display':float(lower),'certified_BCC_upper_bound_decimal_display':float(upper),'certified_lower_to_BCC_upper_ratio_decimal_display':float(lower/upper),'all_exact_assertions_passed':True}
    (base/'verification.json').write_text(json.dumps(out,indent=2));print(json.dumps(out,indent=2))
if __name__=='__main__':main()
