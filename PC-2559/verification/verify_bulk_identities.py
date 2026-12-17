"""Exact polynomial checks of the local conductivity tests; no hydrodynamic simulation."""
from math import comb
from sympy import symbols, Rational, diff, expand, simplify
qm,q0,q1,qp,p0,p1=symbols('qm q0 q1 qp p0 p1')
k=symbols('k')
def V(r):
    return r**2/2+r**4/4
U=V(q0-qm)+V(q1-q0)+V(qp-q1)+k*(q0*q0+q1*q1)/2
q=(q0,q1)
p=(p0,p1)
u=tuple(diff(U,x) for x in q)
def A(a,g):
    return p[a]*diff(g,q[a])-u[a]*diff(g,p[a])
def Z(a,g):
    return -A(a,g/p[a])
def f_mul(a,b,w):
    # The initial p_a exponent guarantees polynomial divisibility wherever required.
    it=[w]
    for _ in range(3):
        it.append(expand(Z(a,it[-1])))
    result=0
    for r in range(1,4):
        v=expand(-A(b,it[3-r]))
        for _ in range(r-1):
            v=expand(Z(a,v))
        result += (-1)**r*comb(3,r)*v/p[a]
    return expand(result),it[3]
h_terms=(p0**7*p1,p0*p1**7,Rational(7,3)*p0**5*p1**3,Rational(7,3)*p0**3*p1**5)
out=[0,0]
for H in h_terms:
    a=0 if H.as_powers_dict()[p0]>H.as_powers_dict()[p1] else 1
    b=1-a
    ua,ub=f_mul(a,b,(-1)**a*p[a]*H/6)
    assert ua.is_polynomial(qm,q0,q1,qp,p0,p1,k) and ub.is_polynomial(qm,q0,q1,qp,p0,p1,k)
    assert expand(ua.subs(p[a],-p[a])+ua)==0 and expand(ua.subs(p[b],-p[b])-ua)==0
    assert expand(ub.subs(p[b],-p[b])+ub)==0 and expand(ub.subs(p[a],-p[a])-ub)==0
    out[a]+=ua
    out[b]+=ub
assert expand(A(0,out[0])+A(1,out[1])-(p0**8-p1**8))==0
b=diff(V(q1-q0),q1,2)
h=p0*p1/b
assert simplify(A(0,A(1,h))-A(1,A(0,h))-(p0*p0-p1*p1))==0
G=p1*p1/2+k*q1*q1/2+V(q1-q0)+2*V(qp-q1)
assert expand(A(0,G)+p0*diff(V(q1-q0),q1))==0
assert expand(A(1,G)+p1*diff(V(qp-q1),qp))==0
print('PASS: two local divergence identities, all four polynomial/flip-parity certificates, and both current tests.')
