"""Independent checks of the tensor, cut geometry, and boundary response.
Only Python standard library. These tests do not replace the all-size proof.
"""
from fractions import Fraction as F
from itertools import product
from math import log,exp
from verify_boundary_ising import K,calc

# Construct the edge weights directly from the local tensor functions.
def a(s): return [F(1),F(1),F(1),F(K)**s,F(K)**(-s)]
def b(s): return [F(K)**s,F(K)**(-s),F(1),F(K)**s,F(K)**(-s)]
def c(s): return a(s)
wx={(s,t): sum(x*y for x,y in zip(a(s),b(t)))*K*K for s,t in product((-1,1),repeat=2)}
wy={(s,t): sum(x*y for x,y in zip(c(s),c(t)))*K*K for s,t in product((-1,1),repeat=2)}
assert all(w.denominator==1 for w in [*wx.values(),*wy.values()]); wx={k:int(v) for k,v in wx.items()};wy={k:int(v) for k,v in wy.items()}
assert wx[1,1]==wx[-1,-1] and wx[1,-1]==wx[-1,1]
assert wy[1,1]==wy[-1,-1] and wy[1,-1]==wy[-1,1]
# Exact direct sum over 2^9 spin configurations, independent of transfer code.
L=3; sums=[0]*4
for s in product((-1,1),repeat=L*L):
    w=1
    for x in range(L):
        for y in range(L):
            i=x*L+y
            w*=wy[s[i],s[x*L+(y+1)%L]]
            if x+1<L: w*=wx[s[i],s[i+L]]
    f=K*K if s[0]==1 else 1; g=K*K if s[1]==1 else 1
    for j,v in enumerate((1,f,g,f*g)): sums[j]+=w*v
z,z10,z01,z11=sums
ratio=F(z*z11,z10*z01)
assert ratio>F(199,100)
# The exact transfer check computes the same ratio to 32 significant digits.
from decimal import Decimal,localcontext
with localcontext() as ctx:
    ctx.prec=32
    assert str(Decimal(ratio.numerator)/Decimal(ratio.denominator))==calc(L)['mixed_difference_ratio']
print('Independent direct tensor contraction: all 512 spin configurations; exact ratio > 1.99; agrees with transfer calculation.')

# Geometric verification: enumerate all connected bipartitions on several
# finite cylinders and also all singletons, dominoes and three-site connected
# sets on wider cylinders, where short cuts can actually occur.
def graph(L,m,wired):
    V=L*m; E=[(x*L+y,x*L+(y+1)%L) for x in range(m) for y in range(L)]
    E += [(x*L+y,(x+1)*L+y) for x in range(m-1) for y in range(L)]
    if wired: E += [(y,V) for y in range(L)]
    N=V+int(wired); adj=[0]*N
    for u,v in E: adj[u]|=1<<v; adj[v]|=1<<u
    return E,adj

def connected(mask,adj):
    if not mask:return False
    seen=mask&-mask;front=seen
    while front:
        bit=front&-front;front^=bit;v=bit.bit_length()-1
        new=adj[v]&mask&~seen;seen|=new;front|=new
    return seen==mask

def check_cut(L,m,wired,U,E,adj):
    full=(1<<len(adj))-1;W=full^U
    if not connected(U,adj) or not connected(W,adj):return 0,0
    k=sum(((U>>u)^(U>>v))&1 for u,v in E)
    assert k>0
    if 2*k>=L:return 1,0
    dirty={u%L for u,v in E if ((U>>u)^(U>>v))&1 and (v==L*m or u//L!=v//L)}
    clean=set(range(L))-dirty
    assert len(dirty)<=k and clean
    # Choose the side opposite a clean row.
    side=W if U>>min(clean)&1 else U
    if wired:assert not (side>>(L*m)&1)
    coords=[divmod(i,L) for i in range(L*m) if side>>i&1]
    assert all(y in dirty for x,y in coords)
    assert len({x for x,y in coords})*2<=k
    diam=max(abs(x-x2)+min(abs(y-y2),L-abs(y-y2)) for x,y in coords for x2,y2 in coords)
    assert diam<=2*k
    return 1,1

for L,m in [(3,3),(3,6),(4,4)]:
    for wired in (False,True):
        E,adj=graph(L,m,wired);full=(1<<len(adj))-1;nb=ns=0
        # In the wired graph this chooses the side not containing the wire;
        # otherwise one side of each bipartition is chosen by fixing last bit.
        for U in range(1,1<<(len(adj)-1)):
            a0,b0=check_cut(L,m,wired,U,E,adj);nb+=a0;ns+=b0
        print(f'Exhaustive bonds L={L}, m={m}, wired={wired}: {nb} bonds, {ns} short cuts')
for L,m in [(7,7),(10,20),(16,32)]:
    for wired in (False,True):
        E,adj=graph(L,m,wired);V=L*m
        sets={1<<i for i in range(V)};prev=sets.copy()
        for _ in range(2):
            nxt=set()
            for U in prev:
                neighbors=0;tmp=U
                while tmp:
                    b0=tmp&-tmp;tmp^=b0;neighbors|=adj[b0.bit_length()-1]
                neighbors&=((1<<V)-1)^U
                while neighbors:
                    b0=neighbors&-neighbors;neighbors^=b0;nxt.add(U|b0)
            sets|=nxt;prev=nxt
        nb=ns=0
        for U in sets:
            a0,b0=check_cut(L,m,wired,U,E,adj);nb+=a0;ns+=b0
        print(f'Connected sets of size <=3, L={L}, m={m}, wired={wired}: {nb} bonds, {ns} short cuts')
q=F(8,K);A=10**6;eps=A*64*q/(1-64*q)
assert eps<F(1,1000)
mu0=log(float(1/(64*q)))/16;C0=float(A/(1-64*q));C=50*C0*exp(2*mu0)
print(f'Uniform constants: disconnection upper bound {float(eps):.12g}; mu={mu0:.12g}, C={C:.12g}')
print('All independent checks passed.')
