"""Rational certificates for the uniform constants in the proof."""
from fractions import Fraction as Q
from itertools import product
rho, B, g, gamma, gap = Q(1,4), Q(251,50), Q(1,10), Q(20), Q(49,50)
squares = [(-2+x+y+z)**2 for x,y,z in product((-1,1),repeat=3)]
assert min(squares)==1 and max(squares)==25
assert 20-2*B==Q(996,100) and gamma-2*B-rho==Q(971,100)
print("Bloch singular squares (unperturbed):",min(squares),max(squares))
print("j>=1 margin at zero:",20-2*B,"; K>=1 residual/K:",gamma-2*B-rho)
for chosen,other in ((20,31),(31,20)):
    vals=[abs(other-p*chosen) for p in range(4)]
    assert min(vals)>=9 and 4*chosen-other>=49
    print("selected:",chosen,"unused separation:",min(vals))
# P=40/sqrt(15). Upper rational bounds on P,D*,U* imply a lower estimate.
p=Q(10328,1000)
assert p*p>Q(1600,15)
d=(1+g*p)/(1-rho)
a=(1+g*d+B*p)/(gap-rho)
raw=Q(137,10000)
assert raw*raw*(d*d+a*a)<1
assert 30+2*(31+B+1+g)+rho<110
c0=Q(3,1000)
assert min(raw/4,(gamma-2*B-rho)/30,Q(10,3),(20-B-g-rho)/6,
           (9-1-rho)/8,Q(1))>c0
assert (20*4-31-1-rho)>2+2*4
assert 20>2
print("critical forbidden-side residual >",raw)
print("uniform scaled forbidden-side residual >",c0)
print("sufficient perturbation bound for stated proof:",c0/4)
