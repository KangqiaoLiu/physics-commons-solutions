"""Recalculate the finite part of the seven-cluster proof from Solution.lean.
Standard Python, exact int and Fraction arithmetic for all decisions.
Run: python verify_certificate.py submission/Solution.lean
"""
from fractions import Fraction as Q
from hashlib import sha256
from math import factorial
from pathlib import Path
import re
import sys

if not __debug__:
    raise RuntimeError('Run without -O so all assertions execute.')
if len(sys.argv) != 2:
    raise SystemExit('usage: python verify_certificate.py submission/Solution.lean')
data = sys.stdin.buffer.read() if sys.argv[1] == '-' else Path(sys.argv[1]).read_bytes()
print('source sha256', sha256(data).hexdigest())
source = data.decode()
D, bias, radix = 10**60, 10**65, 10**70
n, pendula = range(16), range(7)
q = lambda k: Q(1, 10**k)
roundoff = q(54)
up = lambda x: Q(-(-x*D // 1), D)
row = lambda w: [w // radix**k % radix - bias for k in n]
M, V = {}, {}


def shift(i, k):
    return i if i >= 14 else (i//7)*7 + (i+k) % 7


# Decode all 16 physical rows. The two reference rows are rotated together
# with the two seven-component column blocks; the beam row labels are fixed.
for name, a, b, c, d in re.findall(
        r'def (\w+) : Pack := rotationRows (\d+)\s+(\d+)\s+(\d+)\s+(\d+)', source):
    assert name not in M
    rows = [row(int(x)) for x in (a, b, c, d)]
    M[name] = [[rows[i//7][shift(j, -i)] for j in n] for i in range(14)] + rows[2:]
    assert all(M[name][shift(i, 1)][shift(j, 1)] == M[name][i][j] for i in n for j in n)
for name, digits in re.findall(r'def (\w+) : Pack := !\[([0-9,\s]+)\]', source):
    assert name not in M
    M[name] = [row(int(x)) for x in digits.split(',')]
    assert len(M[name]) == 16
for name, digits in re.findall(r'def (\w+) : ℕ := (\d{200,})', source):
    assert name not in V
    V[name] = row(int(digits))
M['I'] = [[D*int(i == j) for j in n] for i in n]
M['O'] = [[0]*16 for _ in n]
V['J'], V['Z'] = [D]+[0]*15, [0]*16
vnorm = lambda x: max(map(abs, x))
norm = lambda a: Q(max(sum(map(abs, r)) for r in M[a]), D)
vec = lambda x: [Q(v, D) for v in V[x]]
products = columns = 0


def prod(a, b, c, e, factor=Q(1)):
    """Check factor*A*B + C = E with operator-norm residual <= 10^-54."""
    global products
    u, v = factor.numerator, factor.denominator
    residual = max(abs(u*sum(M[a][i][k]*M[b][k][j] for k in n)
                       + v*D*(M[c][i][j]-M[e][i][j])) for i in n for j in n)
    assert 16*residual <= 10**6*v*D, (a,b,c,e)
    products += 1


def col(a, b, c, e):
    global columns
    residual = max(abs(sum(M[a][i][k]*V[b][k] for k in n)
                       + D*(V[c][i]-V[e][i])) for i in n)
    assert residual <= 10**6*D, (a,b,c,e)
    columns += 1


def dynamics(x):
    y, v, z, w = x[:7], x[7:14], x[14], x[15]
    r = [-y[i] - Q(3,5)*v[i] for i in pendula]
    a = Q(32,25)*(-35*z-w-sum(r))
    return v + [ri-a/32 for ri in r] + [w,a]


# Derive the generator, sign reversal and recentering independently.
for j in n:
    assert dynamics(M['I'][j]) == [r[j] for r in M['generator']]
for k, label in [(4,'forward'), (3,'backward')]:
    assert M[label] == [[-D*int(j == shift(i,k)) for j in n] for i in n]
assert norm('generator') <= 61
print('physical generator and signed coordinate maps agree')
T, P, h = Q(48024190253336862647929246825, 10**29), Q(1,5), q(28)
assert 0 < P < T-h and T+h-P <= Q(281,1000)


def multiply(a, b, result, da, db):
    prod(a, b, 'O', result)
    return up(norm(a)*db + da*(norm(b)+db) + roundoff)


for family, t in [('F', P), ('G', T-P)]:
    x = t/4096
    assert 61*x <= Q(1,200)
    u, err = 'I', Q(0)
    for j in range(1,16):
        out = family+'h'+str(j)
        prod('generator', u, 'I', out, x/(16-j))
        err = up(Q(1,200)*err/(16-j)+roundoff)
        u = out
    err = up(err+2*Q(1,200)**16/factorial(16))
    assert err <= q(48)
    for j in range(1,13):
        out = family+'p'+str(j)
        err = multiply(u, u, out, err, err)
        u = out
    assert err <= q(38) and norm(u) <= 8
    print(family, 'nominal exponential error numerator over 10^60:', int(err*D))

# For |delta|<=h use exp(delta L) = I+delta L + R. Bound ||R G(T)||.
assert (8+q(38))/(2*(1-61*h)) <= 8
rem = (1+61*h)*q(38) + 8*(61*h)**2
for sign, g in [(-1,'Glo'),(1,'Ghi')]:
    prod('generator','Gp12','Gp12',g,sign*h)
assert rem+roundoff <= q(35) and rem+8*61*h <= q(24)
prod('Gp12','Fp12','system','forward')
prod('inverse','system','O','I')
assert norm('inverse') <= 10
dr = 8*q(38)+q(24)*(8+q(38))+roundoff
assert 10*dr+roundoff <= Q(1,2)

# The root equality is supplied by continuity and IVT as described in the
# proof. Check the inverse residual, the signs and all neighborhoods it uses.
for key, g, delta in [('lo','Glo',q(35)), ('hi','Ghi',q(35)), ('0','Gp12',q(24))]:
    x, dx, y, v = [s+key for s in ('X','dX','Y','V')]
    assert all(V[x][i]-V[dx][i] == V['J'][i] for i in n)
    assert vnorm(V[dx]) <= 2*D and vnorm(V[y]) <= D
    col('Fp12',dx,'J',y)
    col(g,y,'Z',v)
    col('forward',x,'Z',v)
    dy = 2*q(38)+roundoff
    d = 20*(2*roundoff+delta+9*dy)
    if key == 'lo':
        assert vec(x)[0] + d < 0
    if key == 'hi':
        assert vec(x)[0] - d > 0
    if key == '0':
        assert d <= q(21) and 9*d+dy <= q(20) and d+roundoff <= q(20)
    print('trial', key, 'angle 0 numerator over 10^60:', V[x][0])

# Directly certify every endpoint sign and the energy at both leg starts.
for key in ('X0','Y0','V0'):
    x = vec(key)
    assert min(x[7], -x[10])-q(20) >= Q(2,25)
    assert min(x[1], x[2], -x[4], -x[5], -x[6])-q(20) >= Q(3,50)
assert vec('Y0')[0] > q(20)
for key in ('dX0','Y0'):
    x = dynamics(dynamics(vec(key)))
    e = 61**2*q(20)
    H = sum((abs(x[i])+e)**2 + (abs(x[i+7]+x[15]/32)+Q(33,32)*e)**2
            for i in pendula) + Q(25,1024)*(abs(x[15])+e)**2 + Q(35,32)*(abs(x[14])+e)**2
    assert H <= 36
    print('upper bound on second-derivative energy', key, '<=', -(-H*1000//1), '/1000')
assert 6*Q(281,1000)**2/8 < Q(3,50) and 7*Q(281,1000)**2/8 < Q(2,25)

# Moving endpoints: bound the error in both normalized incoming fields.
assert all(V['centeredY'][i]+V['J'][i] == V['Y0'][i] for i in n)
for label, j, key in [('Push',0,'centeredY'), ('Wait',3,'V0')]:
    f, u = vec('f'+label), vec('u'+label)
    col('generator',key,'Z','f'+label)
    df = 61*q(20)+roundoff
    residual = max(abs(f[j]*u[i]-f[i]) for i in n)
    assert abs(f[j])-df >= Q(1,10)
    assert (residual+df*(1+vnorm(u)))/(abs(f[j])-df) <= q(15)
    M['q'+label] = [[M['I'][i][k]-(V['u'+label][i] if k==j else 0)
                     for k in n] for i in n]

dp = multiply('qPush','Fp12','pushMat',q(15),q(38))
dw = multiply('qWait','Gp12','waitMat',q(15),q(24))
db = multiply('waitMat','pushMat','bothMat',dw,dp)
err = multiply('backward','bothMat','b1',0,db)
assert err <= q(12)
for j in range(8):
    u = 'b'+str(2**j)
    err = multiply(u, u, 'b'+str(2**(j+1)), err, err)
assert norm('b256') < Q(1,4) and err < Q(1,250)
print('nominal power norm numerator over 10^60:', int(norm('b256')*D))
print('independent propagated error numerator over 10^60:', int(err*D))
print('checked',products,'matrix and',columns,'column products')
print('finite inequalities passed; ||B^256|| <= 1/4+1/250 < 1')
