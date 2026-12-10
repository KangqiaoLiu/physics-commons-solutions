"""Exact independent checks of §§4–5, not Lean verification."""
from itertools import product, combinations
from fractions import Fraction
from random import Random
from functools import reduce
rng=Random(30720405)
I=(1,0,0,1);P=(0,0,0,1);G=(2,0,0,1)
def mul(a,b):
    x,y,z,w=a;u,v,s,t=b
    return x*u+y*s,x*v+y*t,z*u+w*s,z*v+w*t
def scale(c,a):return tuple(c*x for x in a)
def tr(a):return a[0]+a[3]
def rawletter(j,x):
    if x==-1:return (0,0,-1,0)
    if x==0:return (-1,0,0,1)
    return (0,2,1 if j%2 else -1,0)
def normletter(j,x):return rawletter(j,x) if x!=1 else (0,1,1 if j%2 else -1,0)
def prod(w,start=1,letter=rawletter):return reduce(mul,(letter(j,x) for j,x in enumerate(w,start)),I)
def block(k,b):return [-1,1]+([1,1] if b else [0,0])+[0]*(2*k-2)
def cos(j,k):return 1 if j%4==k%4 else -1 if j%2==k%2 else 0
def flatten(xs):return sum(xs,[])
def contexts(w):
    pre=[I];suf=[I]*(len(w)+1)
    for i,x in enumerate(w,1):pre.append(mul(pre[-1],rawletter(i,x)))
    for i in reversed(range(len(w))):suf[i]=mul(rawletter(i+1,w[i]),suf[i+1])
    return pre,suf
c1=0
for k in range(1,401):
    for b in (False,True):
        w=block(k,b);assert len(w)==2*(k+1) and sum(w)==2*b
        assert prod(w)==scale(-4 if b else -2,P);c1+=1
print('PASS marked block products and lengths:',c1,flush=True)
c2=c3=c4=0
for r in range(1,6):
    M=2*r+1
    for extra in (0,3):
        spec=[(r+3+(extra if i==2*M-1 else 0),i//2 if i%2==0 else None) for i in range(2*M)]
        lengths=[2*(k+1) for k,_ in spec];L=sum(lengths)
        assert L==4*M*(r+4)+2*extra
        sets=[frozenset(i for i in range(M) if mask>>i&1) for mask in range(1<<M)] if r<=2 else [frozenset(i for i in range(M) if rng.randrange(2)) for _ in range(5)]
        reference={}
        for S in sets:
            ws=[block(k,i in S) for k,i in spec];orig=flatten(ws);assert sum(orig)==2*len(S)
            factor=reduce(lambda x,y:x*y,(-4 if i in S else -2 for _,i in spec),1)
            assert tr(prod(orig))==factor!=0;c2+=1
            off0=0
            for bi,n in enumerate(lengths):
                bj=(bi+1)%len(spec);U=ws[bi]+ws[bj];outside=flatten([ws[(bi+j)%len(spec)] for j in range(2,len(spec))]);W=U+outside
                assert len(outside)>0 and len(U)%2==0 and W==orig[off0:]+orig[:off0]
                ui=spec[bi][1] if spec[bi][1] is not None else spec[bj][1]
                assert not (spec[bi][1] is not None and spec[bj][1] is not None)
                pre,suf=contexts(W);pu,su=contexts(U);den=tr(pre[-1]);du=pu[-1][3]
                assert den==factor and du!=0
                for off in range(n):
                    for width in range(1,r+1):
                        assert off+width<=len(U)
                        repl=list(product((-1,0,1),repeat=width)) if width<=2 else [tuple((s*7+off+q)%3-1 for q in range(width)) for s in range(3)]
                        row=U[off:off+width];assert row==W[off:off+width]
                        num=0
                        for v in repl:
                            V=prod(v,off+1);a=tr(mul(mul(pre[off],V),suf[off+width]));b=mul(mul(pu[off],V),su[off+width])[3]
                            assert a*du==b*den;c3+=1
                            coeff=(sum((q+1)*(x+2) for q,x in enumerate(row+list(v)))+off0+off)%13-6;num+=coeff*a
                        R=Fraction(num,den);key=(off0+off,width,ui in S)
                        if key in reference:assert R==reference[key];c4+=1
                        else:reference[key]=R
                off0+=n
print('PASS full marked MPS amplitudes:',c2,flush=True)
print('PASS exact local ratio identities (including seam and marker replacement):',c3,flush=True)
print('PASS repeated one-bit row comparisons:',c4,flush=True)
c5=0
for n in range(13):
    for w in product((0,1),repeat=n):
        p=w.count(1)
        for start in (1,2):
            raw=prod(w,start);normalized=prod(w,start,normletter)
            assert raw==scale(2**(p//2),normalized if p%2==0 else mul(G,normalized));c5+=1
print('PASS arbitrary-phase integer/normalized transfer bridge:',c5,flush=True)
c6=0
for L in range(4,15,2):
    for k in (2,4):
        for pos in combinations(range(1,L+1),k):
            w=[1]*L
            for j in pos:w[j-1]=0
            a=tr(prod(w));assert bool(a)==(sum(j%2 for j in pos)%2==(L%4==2))
            if a==0:continue
            for i,j in enumerate(pos):
                lo=pos[i-1]+1 if i else 1;hi=pos[i+1] if i+1<k else L+1
                for new in range(lo,hi):
                    v=w[:];v[j-1]=1;v[new-1]=0
                    assert tr(prod(v))==cos(j,new)*a;c6+=1
print('PASS separated-defect exact ratio and nonzero tests:',c6,flush=True)
c7=0
for r in range(1,101):
    bound=4*(2*r+1)*(r+4)
    for seam in (0,2):
        L=bound+(seam-bound%4)%4;e=[2*(r+2)*(i+1) for i in range(4)];o=[x+1 for x in e]
        pairs=[(e[i],o[(i+1)%4]) for i in range(4)]
        tests=([tuple(sorted(x)) for x in pairs]+[(e[0],e[1],e[2],o[3]),(o[0],o[1],o[2],e[3])]) if seam==2 else [(e[0],e[1])]
        for pos in tests:
            assert all(r<j and j+r<L for j in pos) and all(k-j>r for j,k in zip(pos,pos[1:]))
            assert len(pos)%2==0 and sum(j%2 for j in pos)%2==(seam==2)
            if r<=8:
                w=[1]*L
                for j in pos:w[j-1]=0
                assert tr(prod(w))!=0
            c7+=1
        if seam==2:assert sorted(x for t in tests[:4] for x in t)==sorted(x for t in tests[4:] for x in t)
for _ in range(1000):
    F=Fraction(rng.randrange(-20,20),rng.randrange(1,20));x=[Fraction(rng.randrange(-20,20),rng.randrange(1,20)) for _ in range(8)]
    pair=[F+x[i]+x[4+(i+1)%4] for i in range(4)]
    four=[F+x[0]+x[1]+x[2]+x[7],F+x[4]+x[5]+x[6]+x[3]]
    assert sum(four)-sum(pair)==-2*F
print('PASS explicit extra-sector geometry and parity tests:',c7,flush=True)
print('PASS exact linear elimination identities: 1000',flush=True)
print('All Python checks passed. These tests are not Lean verification.',flush=True)
