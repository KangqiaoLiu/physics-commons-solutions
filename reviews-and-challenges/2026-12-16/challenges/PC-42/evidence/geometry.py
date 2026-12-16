"""Check the coordinate formulas symbolically; the global argument is in ANALYSIS.md."""
import sympy as s

print("SymPy", s.__version__)
t, b, z = s.symbols("t b z", real=True)
T = t - s.log(1 + z*s.exp(t-b))
u = z*s.exp(t-b)
assert s.simplify(T.diff(t) - 1/(1+u)) == 0
assert s.simplify(T.diff(b) - u/(1+u)) == 0
# At z=1, exp(T-b) = exp(t-b)/(1+exp(t-b)) lies in (0,1).
a = s.symbols("a", positive=True)
y = a/(1+a)
assert s.cancel(y/(1-y) - a) == 0
print("PASS: time and boundary derivatives; inverse in exponential coordinates")
# Formal spatial gradient of b; the check is valid for every smooth b.
grad = s.Matrix(1,3,s.symbols("p1:4"))
w = s.symbols("w", nonnegative=True)    # w = z exp(t-b)
J = s.eye(4)
J[0,0], J[0,1:] = 1/(1+w), w/(1+w)*grad
Q = s.eye(4)
Q[0,0], Q[0,1:] = 1+w, -w*grad
eta = s.diag(-1,1,1,1)
g = J.T*eta*J
assert (J*Q-s.eye(4)).applyfunc(s.cancel) == s.zeros(4)
assert s.cancel(g.det(method="domain-ge") + 1/(1+w)**2) == 0
assert (Q.T*g*Q-eta).applyfunc(s.cancel) == s.zeros(4)
assert g.subs(w,0) == eta
print("PASS: det g = -1/(1+w)^2; inverse-chart pullback and w=0 give Minkowski")
