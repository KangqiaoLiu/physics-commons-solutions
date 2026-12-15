#!/usr/bin/env python3
"""Independent finite-size checks of the same-band construction.
Negative, zero and positive winding, point-gap and interpolation tests.
No numerical quadrature is used to count the exact integer preimages.
"""
import platform
from itertools import product, combinations
from fractions import Fraction as Q
import numpy as np
from math import pi
I=np.eye(2,dtype=complex)
pauli=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]],complex)
e21=np.array([[0,0],[1,0]],complex)

def slots(K,R,labels):
    assert len(labels)==K+1 and max(map(abs,labels))<=R
    targets=[0]+[6+100*u for u in range(K)]  # units of delta
    # exactly 2R reserved nodes per target; even and odd alternate
    q=[]
    for val,b in zip(targets,labels):
        for ell,odd in product(range(R),range(2)):
            active=(ell<abs(b) and odd==int(b<0))
            q.append(val+(1 if active else -1))
    return targets, q

def rational():
    count=0
    for K in (1,2):
        R=2
        delta=Q(1,100*K)
        beta=delta**2/128
        assert 1/Q(K)-22*delta-2*beta>77*delta
        assert delta**2/32-beta>delta**2/64
        for labels in product(range(-R,R+1),repeat=K+1):
            targets,q=slots(K,R,labels)
            assert min(q)>=-1 and max(q)<100*K
            for t,b in zip(targets,labels):
                D=0
                for j,v in enumerate(q):
                    for l,r in product(range(2),repeat=2):
                        X=v-t-2*l-2*r
                        assert abs(X)>=1
                        if X>0:
                            D+=(-1)**(j+l+r)
                assert D==b
            count+=1
        print('exact signed-node profiles, K',K,':',(2*R+1)**(K+1))
    print("exact profile count:",count)


def coefficients(K,R,labels):
    ts,v=slots(K,R,labels)
    M=R*(K+1)
    # Correlate the Fourier vector directly to form finite hopping:
    # coefficient at r is (2M-|r|)/(2M)^2 sum c_j exp(-i r x_j).
    node=np.arange(2*M)*pi/M
    delta=1/(100*K)
    val=delta*np.array(v)
    coeff={}
    for r in range(1-2*M,2*M):
        coeff[r,0,0]=sum(val*np.exp(-1j*r*node))*(2*M-abs(r))/(2*M)**2*I
    coeff[0,0,0]+=-2*delta*I+delta**2/128*e21
    for j in range(3):
        for sign in (-1,1):
            shift=[0]*3
            shift[j]=(M if j==0 else 1)*sign
            key=tuple(shift)
            coeff[key]=coeff.get(key,0)+delta*((0 if j==0 else I)+sign*pauli[j])/2
    return coeff

def realspace(L,theta,K,R,labels):
    coords=list(product(*(range(l) for l in L)))
    mt={x:i for i,x in enumerate(coords)}
    h=np.zeros((2*len(coords),2*len(coords)),complex)
    for shift,b in coefficients(K,R,labels).items():
        for j,x in enumerate(coords):
            y=np.array(x)+shift
            s=y//L
            i=mt[tuple(y%L)]
            h[2*i:2*i+2,2*j:2*j+2]+=np.exp(1j*np.dot(theta,s))*b
    return h

def symbol(k,K,R,labels):
    ts,v=slots(K,R,labels)
    M=R*(K+1)
    x,y,z=k
    delta=1/(100*K)
    prob=np.abs(np.exp(1j*(x-np.arange(2*M)*pi/M)[:,None]*np.arange(2*M)).mean(axis=1))**2
    assert abs(sum(prob)-1)<1e-12
    val=delta*(prob@np.array(v)-2+np.cos(y)+np.cos(z))
    mat=val*I+1j*delta*(np.sin(M*x)*pauli[0]+np.sin(y)*pauli[1]+np.sin(z)*pauli[2])
    return mat+delta**2/128*e21

def test_fourier():
    rng=np.random.default_rng(12154710)
    cnt=0;worst=0
    for K in (1,2):
        R=2
        for L in [(1,1,1),(2,3,1),(3,2,2)]:
            for _ in range(6):
                th=rng.uniform(-pi,pi,3)
                label=rng.integers(-R,R+1,K+1)
                h=realspace(L,th,K,R,label)
                coords=np.array(list(product(*(range(l) for l in L))))
                for n in coords:
                    k=(th+2*pi*n)/L
                    U=np.kron(np.exp(-1j*coords@k)[:,None]/len(coords)**.5,I)
                    err=np.linalg.norm(h@U-U@symbol(k,K,R,label))
                    worst=max(err,worst)
                    cnt+=1
    assert worst<2e-13
    print('cut-gauge Fourier columns (doublets):',cnt,'max residual',f'{worst:.4g}')

def transfer(mask,i,j):
    bit=(1<<j)
    if not (mask & bit):return
    x=mask^bit
    if x&(1<<i):return
    s=(-1)**((mask&(bit-1)).bit_count()+(x&((1<<i)-1)).bit_count())
    return x|(1<<i),s

def fock(L,K,m,labels):
    # Full fixed total charge, including transfers among copies. The
    # orbital order alternates reservoir and mobile slots in each copy.
    th=np.array([.853,-.637,1.017])
    R=2
    v=int(np.prod(L)); M=2*m*v; alpha=1-6/(100*K)
    H=np.kron(np.eye(m),realspace(L,th,K,R,labels))
    entries=[(int(i),int(j),H[i,j]) for i,j in np.argwhere(abs(H)>1e-14)]
    sea=sum(1<<(2*i) for i in range(M))
    sign={}
    for hole,mob in product(range(M),repeat=2):
        mk,s=transfer(sea,2*mob+1,2*hole)
        sign[mk]=(hole,mob,s)
    cnt=0;hit=0
    for bits in combinations(range(2*M),M):
        z=sum(1<<i for i in bits)
        occ=sum(i%2 for i in bits)
        diag=alpha*occ-m/K
        if occ==1:
            hit+=1
            h,j0,sgn=sign[z]
            col=np.zeros(M,complex);col[j0]=diag
        if occ==0:assert abs(diag+m/K)<1e-14
        if occ>=2:assert diag-(5+1/(128*100*K))*occ/(100*K)>0
        for i,j,t in entries:
            r=transfer(z,2*i+1,2*j+1)
            if r is None:continue
            new,s=r
            assert all((z>>x)&1==(new>>x)&1 for x in range(0,2*M,2))
            if occ==1:
                h2,i0,sgn2=sign[new]
                assert h==h2 and j==j0 and i==i0
                col[i0]+=t*s*sgn*sgn2
        if occ==1:
            col[j0]-=diag
            assert np.linalg.norm(col-H[:,j0])<1e-12
        cnt+=1
    assert hit==M*M
    print("full-sector CAR",L,'K',K,'m',m,'configurations',cnt,'one-hole states',hit,
          'predicted W',0 if m<K else 2*m*m*v*labels[1+m-K])
    return cnt

def physical():
    cnt=0
    for K,L,m,labels in [
      (1,(2,1,1),1,[1,-2]),(2,(1,1,1),1,[1,1,0]),(2,(2,1,1),2,[1,1,0])]:
        cnt+=fock(L,K,m,labels)
    print("total full-charge configuration checks",cnt)

def path():
    # The m=2 gap obstruction is witnessed at an actual same-twist
    # transition. At x_j=pi*2/3 the first K=2, R=1 reserved even node
    # changes from + to -. Simultaneously m=1 stays far from resonance.
    K=2; R=1; x=2*pi/3
    h0=realspace((1,1,1),[x,0,0],K,R,[1,1,0])
    h1=realspace((1,1,1),[x,0,0],K,R,[1,0,0])
    A=(h0+h1)/2-6/(100*K)*I
    assert np.linalg.norm(A[:,1])<1e-13
    print('m=2 interpolating kernel residual',f'{np.linalg.norm(A[:,1]):.4g}')


if __name__=='__main__':
    print('Python',platform.python_version(),'NumPy',np.__version__)
    rational();test_fourier();physical();path()
