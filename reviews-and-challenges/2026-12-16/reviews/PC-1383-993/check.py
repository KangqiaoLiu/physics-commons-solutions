"""PC-1383 review. Independent algebra diagnostics; not a convergence proof.
Run: python check.py  (Python 3.10+, mpmath 1.3.0). No network or input files.
"""
import sys
from itertools import product
import mpmath as mp
mp.mp.dps = 36
print("Python", sys.version.split()[0], "mpmath", mp.__version__, "dps", mp.mp.dps)

# Triple pole: A = omega_0 = 1, Gamma = 2, beta = 2*pi, hence J(u)=u/(1+u^2)^2.
# Test the collision residue against quadrature with no residue input.
def direct(t):
    def J(u):
        return u/(1+u*u)**2
    def thermal(u):
        return 2*J(u)*mp.cos(t*u)/mp.expm1(2*mp.pi*u) if u else 1/mp.pi
    correction = mp.quad(thermal, [0,1,3,8,20])  # omitted absolute tail < 1e-54
    if t == 0:
        return correction + mp.quad(J, [0,1,mp.inf])
    return correction + mp.quadosc(lambda u: J(u)*mp.exp(-1j*t*u), [0,mp.inf], omega=t)

def series(t):
    main = mp.exp(-t)*(mp.mpf(1)/16 + mp.pi**2/12 - t**2/8 - 1j*mp.pi*t/4)
    if not t:
        return main - mp.mpf(5)/16   # telescoping tail at zero
    terms = int(mp.ceil(110/t))+2
    return main - mp.fsum(j*mp.exp(-j*t)/(j*j-1)**2 for j in range(2,terms))
for t in map(mp.mpf, ("0", "0.75", "2", "5")):
    x, y = direct(t),series(t)
    print("t", mp.nstr(t,4), "C", mp.nstr(x,19), "abs_error", mp.nstr(abs(x-y),6), flush=True)
    assert abs(x-y)<mp.mpf('1e-28')

# Test cross-interval phase and Gaussian signs. The comparison uses a finite
# quadrature as an algebra fixture: no claim that a discrete bath relaxes.
def ip(x,y):
    return mp.fsum(a.conjugate()*b for a,b in zip(x,y))
def add(x,y):
    return [a+b for a,b in zip(x,y)]
def mul(k,x):
    return [k*a for a in x]
freq = [mp.mpf(j)/11 for j in (1,9,35)]
g = [mp.sqrt(u)/(1+u*u) for u in freq]
def gt(t):
    return [z*mp.exp(1j*u*t) for u,z in zip(freq,g)]
m = [mp.coth(mp.pi*u) for u in freq]
def thermal_W(vs):
    x = mul(0,g)
    phase = mp.mpf(0)
    for y in vs:
        phase -= ip(x,y).imag
        x = add(x,y)
    return mp.exp(1j*phase - mp.fsum(mi*abs(xi)**2 for mi,xi in zip(m,x))/2)
def C(t):
    return mp.fsum(z*z*(mi*mp.cos(t*u)-1j*mp.sin(t*u)) for u,z,mi in zip(freq,g,m))
times = [mp.mpf(j)/17 for j in (2,7,9,14)]
disps = [gt(t) for t in times]
mat = {(i,j):C(times[i]-times[j]) for i in range(4) for j in range(i)}
maxerr = 0
count = 0
for signs in product((-1,1),repeat=8):
    c,a = signs[:4],signs[4:]
    bra = [mul(s,z) for s,z in zip(c,disps)]
    ket = [mul(-s,z) for s,z in zip(a,disps)]
    exact = thermal_W(bra+ket[::-1])
    product_blocks = thermal_W(bra[:2]+ket[:2][::-1])*thermal_W(bra[2:]+ket[2:][::-1])
    increment = mp.fsum((c[i]-a[i])*(mat[i,j]*a[j]-mat[i,j].conjugate()*c[j])
                         for i in (2,3) for j in (0,1))
    err = abs(exact-product_blocks*mp.exp(increment))
    maxerr = max(maxerr,err)
    count += 1
print("two-block sign tests",count,"max_abs_error",mp.nstr(maxerr,6))
assert count==256 and maxerr<mp.mpf('1e-30')
print("PASS")
