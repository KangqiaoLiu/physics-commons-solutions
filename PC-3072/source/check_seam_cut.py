"""Exact finite regression tests for the cut-based derivation in PeriodicSeam.lean.
No translation invariance is used. Cut rotations preserve the complete labeled
configuration. These tests do not compile or prove the Lean source.
"""
from dataclasses import dataclass

RULE = {('0++','++0'):-1,('-0','0-'):-1,('-+0','0-+'):1,
        ('0+-','+-0'):1,('+00','00+'):1,('-++','++-'):1}
RULE.update({(b,a):s for (a,b),s in list(RULE.items())})

def labeled(j,w):
    n=len(w)
    return tuple(w[(i-j)%n] for i in range(n))

@dataclass
class Path:
    j:int
    w:str
    sign:int=1
    def cut(self,q):
        old=labeled(self.j,self.w)
        self.j+=q
        self.w=self.w[q:]+self.w[:q]
        assert labeled(self.j,self.w)==old
    def at(self,j):
        self.cut((j-self.j)%len(self.w))
    def move(self,i,a,b):
        assert self.w[i:i+len(a)]==a,(self.j,self.w,i,a,b)
        self.sign*=RULE[a,b]
        self.w=self.w[:i]+b+self.w[i+len(a):]
    def right(self,i,k):
        for t in range(k): self.move(i+2*t,'0++','++0')
    def left(self,i,k):
        for t in range(k): self.move(i+2*(k-1-t),'++0','0++')

def sec23(k,j):
    p='+'*(2*k+2); n=len(p)+2
    start='0'+p+'-'; end=p+'0-'
    a=Path(j,start); a.right(0,k+1)
    b=Path(j,start); b.cut(n-1); b.move(0,'-0','0-'); b.move(0,'0-+','-+0'); b.at(j)
    assert b.w=='+0'+'+'*(2*k+1)+'-'
    b.right(1,k); b.move(n-3,'0+-','+-0'); b.move(n-2,'-0','0-')
    assert a.w==b.w==end and a.sign==-b.sign
    assert labeled(a.j,a.w)==labeled(b.j,b.w)==labeled(j,end)
    assert a.sign==(-1)**(k+1) and b.sign==(-1)**k
    # Canonical cut changes coordinate, not physical configuration.
    c=Path(j,p+'-0'); c.cut(n-1)
    assert c.w==start

def adjacent(k,j):
    p='+'*(2*k+2); n=len(p)+2; start=p+'00'
    a=Path(j,start); a.left(0,k+1); assert a.w=='0'+p+'0'
    a.cut(n-2); a.move(0,'+00','00+'); a.at(j)
    assert a.w==start and labeled(a.j,a.w)==labeled(j,start)
    assert a.sign==(-1)**(k+1)
    if (k+1)%2: assert a.sign==-1
    # In the adjacent-zero equation, the two one-minus words at j+1
    # match the canonical words at j+1 and j, respectively.
    c=Path(j,p+'+-'); c.cut(1)
    assert c.w==p+'-+'
    assert labeled(j+1,p+'+-')==labeled(j+1,'+'+p+'-')

def gapped(k,j):
    p='+'*(2*k+2); n=len(p)+4; start='+'+p+'0+0'
    a=Path(j,start); a.left(1,k+1); assert a.w=='+0'+p+'+0'
    a.move(n-3,'++0','0++'); a.cut(n-1); a.move(0,'++0','0++'); a.at(j)
    assert a.w==start and labeled(a.j,a.w)==labeled(j,start)
    assert a.sign==(-1)**(k+1)
    if (k+1)%2: assert a.sign==-1
    # The two single-minus words in the gapped-zero equation at j+1.
    prefix='+'+p
    c=Path(j,'+'*(n-1)+'-'); c.cut(1)
    assert c.w==prefix+'+-+'
    assert labeled(j+1,prefix+'++-')==labeled(j+1,'+'*(n-1)+'-')

def top_two(k,j):
    n=2*k+4; w='+'*(n-1)+'-'
    a=Path(j,w); a.cut(2); a.move(n-3,'-++','++-')
    assert a.w==w and a.sign==1
    assert labeled(a.j,a.w)==labeled(j+2,w)

if __name__=='__main__':
    counts=[0]*4
    for k in range(100):
        for j in (0,1,2*k+3,2*k+7,17):
            sec23(k,j); counts[0]+=1
            adjacent(k,j); counts[1]+=1
            gapped(k,j); counts[2]+=1
            top_two(k,j); counts[3]+=1
    print('PASS: cut-based §2.3 paths, adjacent-zero cycles, gapped-zero cycles, top shifts:',counts)
    print('L=4,...,202 for §2.3/adjacent/top; L=6,...,204 for gapped (all even).')
    print('Tests compare labeled configurations and exact signs, not rotation-invariant amplitudes.')
