#!/usr/bin/env python3
"""PC-4710 rotated independent replay; no import from author code.

Combinatorial integer checks and exact rational eigenvectors test algebra.
Transfer/Berry and singular-value computations are numerical diagnostics.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import lcm, pi
import platform

import numpy as np
import scipy
from scipy.linalg import svdvals

AZ, DP, DM, BT, FT = range(5)
BETA, G, GAP, RADIUS, T = .02, .1, .98, .25, 1.
OMEGAS = {DP: 20, DM: 31}
DEN = lcm(50, 10, 2*5, 2*13, 2*17)
ZERO = (0, 0)

def add(a, b):
    return (a[0]+b[0], a[1]+b[1])

def neg(a):
    return (-a[0], -a[1])

def conj(a):
    return (a[0], -a[1])

def times(a, b):
    return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])

def gi(a, b=0):
    x, y = Q(a)*DEN, Q(b)*DEN
    assert x.denominator == y.denominator == 1
    return int(x), int(y)

def put(mapping, k, v):
    mapping[k] = add(mapping.get(k, ZERO), v)

def car(mask, ops):
    sg = 1
    for p, create in ops:
        if ((mask >> p) & 1) == create:
            return
        if (mask & ((1 << p)-1)).bit_count() & 1:
            sg = -sg
        mask ^= 1 << p
    return mask, sg

def bits_for(size, count):
    for inds in combinations(range(size), count):
        yield sum(1 << i for i in inds)

def shifted(cell, axis, sign, sizes, closed):
    cc=list(cell)
    cc[axis] += sign
    if 0 <= cc[axis] < sizes[axis]:
        return tuple(cc), (Q(1),Q(0))
    if axis == 2 and not closed:
        return None
    q = [(Q(3,5),Q(4,5)),(Q(5,13),Q(12,13)),(Q(8,17),Q(15,17))][axis]
    cc[axis] %= sizes[axis]
    return tuple(cc), (q[0], sign*q[1])

def physical_onebody(sizes, closed, spectators=True):
    cells = list(product(*map(range, sizes)))
    out = {}
    def op(outorb, inorb, z):
        put(out, (outorb, inorb), z)
    for x in cells:
        for j in range(2):
            op((AZ,x,j),(AZ,x,j),gi(-2))
            if j == 0:
                op((AZ,x,1),(AZ,x,0),gi(Q(1,50)))
            for axis, sgn in product(range(3),(1,-1)):
                nxt = shifted(x, axis, sgn, sizes, closed)
                if nxt is None:
                    continue
                y, ph = nxt
                if axis < 2:
                    op((AZ,y,j),(AZ,x,j),gi(ph[0]/2, ph[1]/2))
                    coeff = (sgn,0) if axis == 0 else (0,sgn if j == 0 else -sgn)
                    a,b = times(ph, coeff)
                    op((AZ,y,1-j),(AZ,x,j),gi(a/2,b/2))
                elif sgn == (1 if j == 0 else -1):
                    op((AZ,y,j),(AZ,x,j),gi(*ph))
            if spectators:
                for k, sgn in ((DP,1),(DM,-1)):
                    op((k,x,j),(k,x,j),gi(OMEGAS[k]))
                    nxt=shifted(x,2,sgn,sizes,closed)
                    if nxt is not None:
                        y,ph=nxt
                        op((k,y,j),(k,x,j),gi(*ph))
    return {k:v for k,v in out.items() if v != ZERO}

def integer_full_fock(sizes, chosen):
    cells = list(product(*map(range,sizes)))
    volume=len(cells)
    orbitals=list(product(range(5),cells,range(2)))  # orbital-major; not author ordering
    idx={x:k for k,x in enumerate(orbitals)}
    tagids=list(product(cells,range(2)))
    faceids=[s for s in tagids if s[0][2]==0]
    vacuum=sum(1<<idx[(FT,x,j)] for x,j in tagids)
    other=DM if chosen==DP else DP

    def occupied(b,k,site):
        return (b>>idx[(k,*site)])&1
    @lru_cache(maxsize=None)
    def frozen_label(b):
        nb=tuple(occupied(b,BT,s) for s in tagids)
        nh=tuple(1-occupied(b,FT,s) for s in tagids)
        v=tuple(a-f for a,f in zip(nb,nh))
        interior=tuple((a,f) for s,a,f in zip(tagids,nb,nh) if s[0][2]>0)
        U=sum(abs(k) for k in v)
        K=U+sum(a*f for a,f in interior)
        p=sum(a*f for s,a,f in zip(tagids,nb,nh) if s[0][2]==0)
        ma,md,mu=(sum(occupied(b,k,s) for s in tagids) for k in (AZ,chosen,other))
        mobile = ma+md+mu
        assert mobile==1-sum(v) and mobile<=1+K
        diagonal=sum((-(OMEGAS[chosen]+10) if s[0][2]==0 else 20)*f+10*a
                     for s,a,f in zip(tagids,nb,nh))
        return (v,interior,K,p-md,mu,mobile), gi(diagonal,-20*K)
    basis=list(bits_for(len(orbitals),2*volume+1))
    complete={b for b in basis if frozen_label(b)[0][2:5] == (0,0,0)}
    aa={}
    terms=[]
    for (dst,src), val in physical_onebody(sizes,False).items():
        terms.append((val, ((idx[src],0),(idx[dst],1))))
        if dst[0]==AZ and src[0]==AZ:
            aa[dst[1:],src[1:]]=val
    for x,s in faceids:
        act=((idx[(AZ,x,s)],0),(idx[(FT,x,s)],0),(idx[(chosen,x,s)],1),(idx[(BT,x,s)],1))
        terms += [(gi(Q(1,10)),act),(gi(Q(1,10)), tuple((i,1-c) for i,c in reversed(act)))]

    descriptors=[(None,site) for site in tagids]+list(product(faceids,tagids))
    ti = {d:i for i,d in enumerate(descriptors)}
    model={}
    model_sign={}
    for a,d in descriptors:
        if a is None:
            state,phase=car(vacuum,((idx[(AZ,*d)],1),))
        else:
            state,phase=car(vacuum,((idx[(FT,*a)],0),(idx[(BT,*a)],1),(idx[(chosen,*d)],1)))
        model[state]=ti[(a,d)]
        model_sign[state]=phase
    assert set(model)==complete
    observed={}
    edges=0
    for occ in basis:
        tag, e=frozen_label(occ)
        if occ in model:
            observed[model[occ],model[occ]]=e
        for coef,op in terms:
            ans=car(occ,op)
            if ans is None:
                continue
            dest,sg=ans
            assert tag==frozen_label(dest)[0]
            edges+=1
            if occ in model:
                h=coef if sg*model_sign[occ]*model_sign[dest]>0 else neg(coef)
                put(observed,(model[dest],model[occ]),h)
    # The parity gauge may put a sign on a channel head matching. It must
    # be unit and the same for all depths of that channel, not an extra link.
    fiber_phase={}
    for site in faceids:
        val=observed[ti[site,site],ti[None,site]]
        assert val in (gi(Q(1,10)),gi(-Q(1,10)))
        fiber_phase[site]=1 if val[0]>0 else -1
    def phased(a):
        return fiber_phase.get(a[0],1) if a[0]==(a[1][0][:2]+(0,),a[1][1]) else 1
    ex={}
    for (i,j),v in aa.items():
        put(ex,(ti[None,i],ti[None,j]),v)
    sign=1 if chosen==DP else -1
    for tag,site in product(faceids,tagids):
        x,j=site
        nxt=shifted(x,2,sign,sizes,False)
        if nxt is not None:
            y,_=nxt
            put(ex,(ti[tag,(y,j)],ti[tag,site]),gi(1))
        if tag==site:
            put(ex,(ti[tag,site],ti[None,site]),gi(Q(1,10)))
            put(ex,(ti[None,site],ti[tag,site]),gi(Q(1,10)))
    obs={k:(v if phased(descriptors[k[0]])*phased(descriptors[k[1]])==1 else neg(v))
         for k,v in observed.items() if v!=ZERO}
    assert obs=={k:v for k,v in ex.items() if v!=ZERO}

    # Periodic spectrum from independently constructed mobile one-body matrices,
    # all tag occupations and all mobile choices, including the full loss term.
    mx=physical_onebody(sizes,True)
    mob_orbs=list(product((AZ,DP,DM),cells,range(2)))
    mi={x:i for i,x in enumerate(mob_orbs)}
    h=np.zeros((len(mi),len(mi)),complex)
    for (i,j),(a,b) in mx.items():
        h[mi[i],mi[j]]=complex(a,b)/DEN
    vals=np.linalg.eigvals(h)
    minimum=np.inf
    periodic_count=0
    @lru_cache(maxsize=None)
    def mobile_sums(k):
        return np.array([sum(v) for v in combinations(vals,k)],dtype=complex)
    for tags in product((0,1),repeat=4*volume):
        nb=np.array(tags[:2*volume])
        nh=np.array(tags[2*volume:])
        k=1+int(sum(nh)-sum(nb))
        if 0<=k<=len(vals):
            # At intermediate loss multipliers, the noncritical real-part
            # certificate is unchanged; replay both endpoints independently.
            energy=20*sum(nh)+10*sum(nb)
            loss=20*sum(nb+nh-nb*nh)
            least=min(np.min(np.abs(mobile_sums(k)+energy-1j*s*loss)) for s in (0.,1.))
            minimum=min(minimum,least)
            periodic_count+=len(mobile_sums(k))
    assert periodic_count==len(basis) and minimum >= GAP-1e-9
    print("full physical CAR replay",sizes,"d"+("+" if sign==1 else "-"),
          "basis",len(basis),"nonzero CAR terms",edges,"critical dimension",len(model),
          "exact Gaussian denominator",DEN,"periodic min distance",f"{minimum:.10f}")

def qparams(kx,ky,n):
    aa=-2+np.cos(n*kx)+np.cos(ky)
    f=1j*np.sin(n*kx)+np.sin(ky)
    return aa, f, BETA-f.conjugate()

def critical(layers,kx,ky,n,tau):
    m,f,j = qparams(kx,ky,n)
    a = np.kron(np.eye(layers), np.array([[m,f],[j,m]],complex))
    S=np.eye(layers,k=-1)
    a[::2,::2]+=S
    a[1::2,1::2]+=S.T
    h=np.zeros((6*layers,6*layers),complex)
    h[:2*layers,:2*layers]=a
    for u in range(4):
        k=(2+u)*layers
        h[k:k+layers,k:k+layers]=S if tau==1 else S.T
        if u in (0,3):
            h[k,u//3]=h[u//3,k]=G
    return h

def lead_tests():
    g=G
    p=(1-RADIUS**2)**(-.5)/g
    d=(1+g*p)/(T-RADIUS)
    a=(1+g*d+5.02*p)/(GAP-RADIUS)
    analytic=1/np.hypot(a,d)
    rng=np.random.default_rng(7274710)
    tests=[(0.,0.,0.),(.01,-.03,.25j),(.13,.29,.25*np.exp(.31j))]
    tests.extend((kx,ky,RADIUS*r*np.exp(2j*pi*e))
                 for kx,ky,r,e in rng.uniform([-.5,-.5,0,0],[.5,.5,1,1],size=(13,4)))
    for sign in (1,-1):
        smallest=1e3
        for L,(kx,ky,E) in product((2,6,13,26),tests):
            v=critical(L+1,kx,ky,1,sign)-E*np.eye((L+1)*6)
            if sign==-1: v=v.conj().T
            ids=[q*(L+1)+z for q in range(6) for z in range(L)]  # raw a rows interleave spin
            ids[:2*L]=list(range(2*L))
            sv=svdvals(v[:,ids])[-1]
            assert sv>analytic-1e-12
            smallest=min(smallest,sv)
        print("half-cylinder finite-support lower check orientation",sign,
              "samples",4*len(tests),"min singular",f"{smallest:.9f}",
              "uniform analytic lower",f"{analytic:.9f}")

def line(kx,ky,n,tau,E=0):
    delta,f,g=qparams(kx,ky,n)
    if tau==1:
        delta,b,c=delta-np.conj(E),np.conj(g),np.conj(f)
    else:
        delta,b,c=delta-E,g,f
    poly=[delta, 1+delta*delta-b*c, delta]
    if abs(delta)<5e-15:
        lam=-delta/poly[1]
    else:
        roots=np.roots(poly)
        lam=roots[np.argmin(np.abs(roots))]
        assert np.max(np.abs(roots))>1
    assert abs(lam)<1
    pencil=np.array([[lam+delta,b*lam],[c,1+delta*lam]],complex)
    _,_,vh=np.linalg.svd(pencil)
    v=vh[-1].conj()
    assert np.linalg.norm(pencil@v)<2e-12
    return v,lam

def cut_frame(width,theta,n,tau,E):
    # Cut forward shift sends last site to e^{i theta} times first.
    # This requires e^{-ik x}, not e^{+ik x}, in the fiber embedding.
    lx,ly=width
    sites=np.array(list(product(range(lx),range(ly))))
    A=len(sites)
    f=np.zeros((2*A,A),complex)
    for u,(j,k) in enumerate(sites):
        mom=(2*pi*np.array([j,k])+theta)/np.array(width)
        v,lam=line(*mom,n,tau,E)
        plane=np.exp(-1j*(sites@mom))/np.sqrt(A)
        f[:,u]=(plane[:,None]*v[None,:]).ravel()
    return f

def chern_checks():
    for wh,n,tau,E,mesh in [((1,1),1,1,0,71),((1,1),1,-1,0,71),
                             ((2,3),1,1,.1+.07j,59),((2,3),1,-1,.1+.07j,59),
                             ((2,1),-2,1,-.09j,81),((2,1),-2,-1,-.09j,81)]:
        A=wh[0]*wh[1]
        grid=(np.arange(mesh)+.071)*2*pi/mesh
        frames=np.zeros((mesh,mesh,2*A,A),complex)
        for j,k in product(range(mesh),repeat=2):
            frames[j,k]=cut_frame(wh,[grid[j],grid[k]],n,tau,E)
        a=frames.conj().swapaxes(2,3)
        overlap_x=np.linalg.det(a@np.roll(frames,-1,axis=0))
        overlap_y=np.linalg.det(a@np.roll(frames,-1,axis=1))
        overlaps=np.min([np.abs(overlap_x).min(), np.abs(overlap_y).min()])
        assert overlaps > .3
        x,y=overlap_x/np.abs(overlap_x),overlap_y/np.abs(overlap_y)
        c=np.angle(x*np.roll(y,-1,axis=0)/(np.roll(x,-1,axis=1)*y)).sum()/(2*pi)
        assert abs(c-tau*n)<1e-9
        print("numerical stable-line Chern cut gauge",wh,"n",n,"orientation",tau,
              "E",E,"mesh",mesh,"Chern",f"{c:.12g}","min link determinant",f"{overlaps:.10f}")

if __name__=="__main__":
    print("Python",platform.python_version(),"NumPy",np.__version__,"SciPy",scipy.__version__)
    for s in ((1,1,1),(1,1,2),(2,1,1)):
        for o in (DP,DM): integer_full_fock(s,o)
    lead_tests()
    chern_checks()
    print("Independent checks completed; none substituted for the infinite-volume proof.")
