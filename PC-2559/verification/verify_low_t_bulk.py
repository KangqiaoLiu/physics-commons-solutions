"""Exact checks for LOW_T_BULK.md. Requires Python 3 and SymPy."""
from sympy import Matrix, Rational, eye, symbols, simplify, factor, zeros

def rows_shift(n):
    return Matrix(n, n, lambda i, j: int(j == (i+1) % n))

def check_ring(n, rho):
    k = (1-rho)**2 / rho
    I = eye(n)
    P = rows_shift(n)
    K = (k+2)*I-P-P.T
    C = K.inv()
    assert C * Matrix([1]*n) == Matrix([1/k]*n)
    W = zeros(n)
    for d in range(1, (n+1)//2):
        c = (rho**d-rho**(n-d))/(2*(1-rho**n))
        W += c * (P**d - P.T**d)
    assert W*K == (P-P.T)/2
    H = W*K
    assert H + H.T == zeros(n) and K*H + (K*H).T == zeros(n)
    gap = (1-rho**2)/rho
    C_periodic = Matrix(n, n,
        lambda i, j: (rho**abs(i-j)+rho**(n-abs(i-j)))/((1-rho**n)*gap))
    assert C == C_periodic

    R = I-P.T
    v = (R[0,:]+R[1,:]).T
    XX = R*C*R.T
    b = (v.T*C*v)[0]
    sigma2 = XX[0,0]
    c = R*C*v
    sumsq = c.dot(c)
    assert b == c[0]+c[1]
    assert sumsq == b - k*(v.T*C*C*v)[0]
    # Enumerate the 15 pairings in each Gaussian six-point expectation
    # in the derivative -1/4 sum_j Cov(a^2,X_j^4).
    def wick(indices):
        if not indices:
            return 1
        return sum(XX[indices[0],indices[t]] *
                   wick(indices[1:t]+indices[t+1:]) for t in range(1,len(indices)))
    gibbs = -sum(wick([i,l,j,j,j,j])-wick([i,l])*wick([j,j,j,j])
                 for i in (0,1) for l in (0,1) for j in range(n))/4
    current = 2*sum(wick([i,l,l,l]) for i in (0,1) for l in (0,1))
    assert gibbs == -3*sigma2*sumsq
    assert current == 6*sigma2*b
    assert gibbs + current == 3*sigma2*(2*b-sumsq)

def check_current_derivative(n):
    from sympy import expand, diff, Poly
    q = symbols("q0:%d" % n)
    p = symbols("p0:%d" % n)
    k = symbols("k")
    r = [q[i]-q[i-1] for i in range(n)]
    force = [x+x**3 for x in r]
    U = [k*q[i]+force[i]-force[(i+1)%n] for i in range(n)]
    def A(g):
        return expand(sum(p[i]*diff(g,q[i])-U[i]*diff(g,p[i]) for i in range(n)))
    J = -sum(p[i]*force[(i+1)%n] for i in range(n))
    Jsym = -sum((p[i]+p[i-1])*force[i] for i in range(n))/2
    G = sum(x**2/2+x**4/4 for x in r)/2
    assert expand(J-Jsym-A(G)) == 0
    G1 = k*sum((q[i]+q[i-1])*r[i]**3 for i in range(n))/2
    G1 -= Rational(3,2)*sum(p[i]**2*(r[i]**2-r[(i+1)%n]**2) for i in range(n))
    assert expand(A(Jsym)-G1) == 0
    assert expand(sum(diff(G1,x,2) for x in p)) == 0
    assert expand(sum(diff(U[i],p[i])-diff(p[i],q[i]) for i in range(n))) == 0
    H = sum(p[i]**2/2+k*q[i]**2/2+r[i]**2/2+r[i]**4/4 for i in range(n))
    assert A(H) == 0  # divergence-free plus A(H)=0 gives E[A(Jsym)]=0
    for expr, bits, degrees in [(G1,0,{4}),(A(G1),1,{4,6})]:
        poly = Poly(expr,*(p+q))
        assert all(sum(d%2 for d in m[:n]) == bits for m in poly.monoms())
        assert {sum(m) for m in poly.monoms()} == degrees
    print("Exact current gauge, Liouville centering, flip parity, and degree checks: N =", n)

if __name__ == "__main__":
    for n in (5,6):
        check_current_derivative(n)
    trials = 0
    for n in (5,6,7,8,9,10,13,14):
        for rho in (Rational(1,5),Rational(1,2),Rational(3,4),Rational(9,10)):
            check_ring(n, rho)
            trials += 1
    print("Exact cyclic matching, harmonic conservation, periodization, and Wick checks:", trials)
    x, gamma = symbols("rho gamma", positive=True)
    k = (1-x)**2/x
    gap = (1-x**2)/x
    sigma2 = 2*(1-x)/gap
    b = 2*(1-x**2)/gap
    sumsq = b + k*b.diff(x)/k.diff(x)
    D0 = factor(b/(8*gamma))
    D1 = factor(3*sigma2*(2*b-sumsq)/(8*gamma))
    assert simplify(D0 - x/(4*gamma)) == 0
    assert simplify(D1 - 3*x**2/(gamma*(1+x)**2)) == 0
    assert k.subs(x,Rational(1,2)) == Rational(1,2)
    print("D(0+):", D0)
    print("D'(0+):", D1)
    print("k=1/2, gamma=1:", [y.subs({x:Rational(1,2),gamma:1}) for y in (D0,D1)])
