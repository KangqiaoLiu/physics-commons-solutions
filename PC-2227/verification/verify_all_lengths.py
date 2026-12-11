"""Finite numerical diagnostics for the all-length analytic construction.
No finite floating-point test certifies rational independence or the theorem.
"""
import itertools, math
from fractions import Fraction
import numpy as np
import mpmath as mp
b=1/64; alpha=2**(1/3); delta=math.pi/1000
R=math.hypot(1,alpha)/2; F=b+R+delta
q=25/28
rate=(1+q)*math.log1p(q)+(1-q)*math.log1p(-q)
qrat=Fraction(25,28)
assert sum(qrat**(2*n)/ (n*(2*n-1)) for n in range(1,5))>Fraction(9,10)
assert 1+Fraction(3,4)+Fraction(3,4)**2/2>2
assert math.log(2)<.75<.9<rate and F<1
small=(math.asin((.05-b)/R)-math.asin((-.05-b)/R))/math.pi
pos=math.acos((.5-b)/R)/math.pi; neg=math.acos((.5+b)/R)/math.pi
assert small<.05 and min(pos,neg)>.2 and .95*.99-.04>q
print(f'R={R:.12f}, F={F:.12f}, rarity rate={rate:.12f}, small-mode fraction={small:.12f}, positive/negative flip fractions={pos:.12f}/{neg:.12f}')
mp.mp.dps=65
for L in range(2,12):
    eps=mp.mpf(0) if L%2 else mp.mpf('.5')
    ks=[2*mp.pi*(m+eps)/L for m in range(L)]
    fs=[mp.mpf(1)/64+(mp.cos(k)+mp.root(2,3)*mp.sin(k))/2 for k in ks]
    es=[mp.sqrt(f*f+(mp.pi/1000)**2) for f in fs]
    assert min(abs(fs[i]**2-fs[j]**2) for i in range(L) for j in range(i))>mp.mpf('1e-55')
    assert abs(mp.fsum(ks)/(2*mp.pi)-int(mp.nint(mp.fsum(ks)/(2*mp.pi))))<mp.mpf('1e-55')
    for f,e in zip(fs,es):
        h=np.array([[delta,float(f)],[float(f),-delta]])
        vals,vecs=np.linalg.eigh(h)
        assert np.allclose(vals,[-float(e),float(e)])
        assert np.allclose(np.abs(vecs.conj().T@np.array([1,1j])/np.sqrt(2))**2,.5)
        assert np.allclose(np.diag(vecs.conj().T@np.array([[0,-1j],[1j,0]])@vecs),0)
    energies=sorted(mp.fsum(s*e for s,e in zip(signs,es)) for signs in itertools.product((-1,1),repeat=L))
    gap=min(y-x for x,y in zip(energies,energies[1:]))
    assert gap>mp.mpf('1e-55')
    ef=np.array([float(e) for e in es]); wf=np.array([float(f/e) for f,e in zip(fs,es)])
    Wcount=sum(abs(e)<=mp.mpf(L)**(mp.mpf(2)/3) for e in energies)
    D0=D=atyp=0; shell=L**(2/3)
    for occ in itertools.combinations(range(2*L),L):
        if (sum(i//2 for i in occ)+(0 if L%2 else L//2))%L: continue
        D0+=1
        E=sum(ef[i//2]*(1 if i%2==0 else -1) for i in occ)
        if abs(E)>shell: continue
        D+=1
        Q=sum(wf[i//2]*(1 if i%2==0 else -1) for i in occ)
        atyp+=abs(Q)>=q*L
    assert D0>=math.comb(2*L,L)/L and D>=Wcount
    assert Wcount/(2**L)>=1-2*math.exp(-L**(1/3)/(2*F**2))
    assert atyp<=2*4**L*math.exp(-rate*L)+1e-9
    print(f'L={L:2d}: D0={D0:7d}, D={D:7d}, D_eff={Wcount:5d}, atyp={atyp:4d}, min supported energy separation={float(gap):.4e}')
for L in (100,101,256,360,1000,1009,10000,10007):
    k=2*np.pi*(np.arange(L)+(0 if L%2 else .5))/L
    f=b+(np.cos(k)+alpha*np.sin(k))/2; e=np.hypot(f,delta)
    s=np.sign(f); E=float(s@e); flips=0
    direction=1 if E>0 else -1
    for i in np.flatnonzero(direction*f>=.5):
        if direction*E<=0: break
        E-=2*s[i]*e[i]; s[i]*=-1; flips+=1
    Q=float(s@(f/e))
    assert abs(E)<=2*F+1e-8 and flips<=math.ceil(.02*L) and Q/L>q
    print(f'L={L:5d}: atypical witness E={E:.9f}, Q/L={Q/L:.9f}, flips={flips}')
