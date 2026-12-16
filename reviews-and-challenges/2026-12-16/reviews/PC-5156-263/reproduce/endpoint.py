"""Independent stress test at NJT=pi using two noncommuting half-periods.
Run with python3 endpoint.py. mpmath is the only nonstandard dependency.
"""
import mpmath as mp
mp.mp.dps = 95
X = mp.matrix([[0, 1], [1, 0]])
Z = mp.matrix([[1, 0], [0, -1]])
I = mp.eye(2)
def op(A):
    return mp.sqrt(mp.eighe(A.H * A, eigvals_only=True)[1])
def run(q):
    a = mp.pi - 2*q
    U = mp.expm(-0.5j*(a*Z - q*X)) * mp.expm(-0.5j*(a*Z + q*X))
    V = mp.expm(-1j*a*Z)
    W = 0.5j*(U - U.H)
    theta = mp.atan2(op(W), mp.re(U[0, 0]+U[1, 1])/2)
    A = (theta/op(W))*W
    assert op(mp.expm(-1j*A)-U) < mp.mpf('1e-65')
    assert 0 < theta < mp.pi - q
    assert op(A-a*Z) <= op(U - V)*(mp.pi-q)/mp.sin(q)
    return (mp.pi-theta)/q, op(U - V)/q, op(A - a*Z)
limits = 2*mp.sqrt(1+1/mp.pi**2), 2/mp.pi, 2*mp.pi*mp.sin(mp.atan(1/mp.pi)/2)
print('mpmath', mp.__version__, 'digits',mp.mp.dps)
print('q      (pi-theta)/q     op(U-V)/q         op(iLog U-iLog V)')
for m in [2, 4, 8, 12, 16, 24]:
    vals = run(mp.mpf(10)**(-m))
    print(f'1e-{m:<2} ',*(mp.nstr(v, 15) for v in vals))
print('limit ',*(mp.nstr(v, 15) for v in limits))
assert max(abs(a-b) for a,b in zip(vals,limits)) < mp.mpf('1e-21')
print("PASS: the 1/q singularity in the logarithm comparison is real at the endpoint.")
