"""Exact finite checks of the parameterized local-move paths in PERIODIC_SOLUTION.md.
These are regression checks, not substitutes for the all-length proof.
All amplitudes along each path satisfy f(before) = factor * f(after).
"""
from fractions import Fraction as F
from itertools import product

RULES = {}
for a,b,c in [('-0','0-',-1), ('00+','+00',1), ('++-','-++',1),
              ('++0','0++',-1), ('0-+','-+0',1), ('0+-','+-0',1),
              ('-+-','0-0',2)]:
    RULES[a,b] = F(c)
    RULES[b,a] = 1/F(c)

class Path:
    def __init__(self,w): self.w=list(w); self.fac=F(1); self.n=len(w)
    def move(self,i,a,b):
        ix=[(i+j)%self.n for j in range(len(a))]
        assert len(set(ix))==len(ix)
        assert ''.join(self.w[j] for j in ix)==a,(self.word,i,a,b)
        self.fac *= RULES[a,b]
        for j,x in zip(ix,b): self.w[j]=x
    @property
    def word(self): return ''.join(self.w)

def canonical(p,z): return '+'*p+'-'+'0'*z

def shift(w,k): return w[-k:]+w[:-k] if k else w

def left_normalize(u):
    """The cut is after the unique minus; prefix u has only + and 0."""
    a=Path(u+'-'); m=len(u)
    while '0' in a.w[:m]:
        i=max(j for j in range(m) if a.w[j]=='0')
        k=m-i-1
        for j in range(k//2): a.move(i+2*j,'0++','++0')
        if k%2: a.move(m-2,'0+-','+-0')
        else: a.move(m-1,'0-','-0')
        m-=1
    assert a.word==canonical(u.count('+'),u.count('0'))
    assert abs(a.fac)==1


def odd_p_shift_one(p,z):
    assert p%2==1 and z>=1
    w=canonical(p,z); a=Path(w)
    a.move(p-1,'+-0','0+-')
    for i in range((p-1)//2): a.move(p-3-2*i,'++0','0++')
    assert a.word==shift(w,1)
    assert a.fac==(-1)**((p-1)//2)


def even_p_many_zeros(p,z):
    assert p%2==0 and z>=2
    a=Path(canonical(p,z))
    a.move(p,'-0','0-')
    a.move(p,'0-0','-+-')
    for i in range(p//2): a.move(p-2-2*i,'++-','-++')
    for i in range(z-2): a.move(-1-i,'0-','-0')
    assert any(a.w[i]==a.w[(i+1)%a.n]=='-' for i in range(a.n))
    assert abs(a.fac)==F(1,2)


def even_p_single_zero(p):
    assert p%2==0 and p>=2
    w=canonical(p,1); a=Path(w); b=Path(w); L=len(w)
    for i in range(p//2): a.move(L-1+2*i,'0++','++0')
    b.move(p,'-0','0-')
    b.move(p,'0-+','-+0')
    for i in range(p//2-1): b.move(2*i,'0++','++0')
    b.move(p-2,'0+-','+-0')
    b.move(p-1,'-0','0-')
    assert a.word==b.word
    assert a.fac==-b.fac


def all_plus_single_minus_shift_two(L):
    w=canonical(L-1,0); a=Path(w)
    a.move(L-1,'-++','++-')
    assert a.word==shift(w,2) and a.fac==1


def zero_pair_vanish(L):
    assert L%4==0 and L>=4
    w='+'*(L-2)+'00'; a=Path(w)
    for i in range(L//2-1): a.move(L-4-2*i,'++0','0++')
    a.move(L-2,'+00','00+')
    assert a.word==w and a.fac==-1


def zero_gap_vanish(L):
    assert L%4==2 and L>=6
    w='+'*(L-3)+'0+0'; a=Path(w)
    for i in range(L//2-2): a.move(L-5-2*i,'++0','0++')
    a.move(L-3,'++0','0++')
    a.move(L-1,'++0','0++')
    assert a.word==w and a.fac==-1


def single_zero_loop(L,j):
    w=['+']*L; w[j]='0'; w=''.join(w); a=Path(w)
    for i in range(L//2): a.move(j+2*i,'0++','++0')
    assert a.word==w and a.fac==(-1)**(L//2)


def main():
    normal_count=0; seam_count=0
    for L in range(4,13):
        for u in product('+0',repeat=L-1):
            left_normalize(''.join(u)); normal_count+=1
    for L in range(4,202,2):
        for p in range(L):
            z=L-p-1
            if p%2 and z: odd_p_shift_one(p,z)
            elif p%2==0 and z>=2: even_p_many_zeros(p,z)
            elif p%2==0 and z==1: even_p_single_zero(p)
            seam_count+=1
        all_plus_single_minus_shift_two(L)
        if L%4==0: zero_pair_vanish(L)
        else: zero_gap_vanish(L)
        single_zero_loop(L,0); single_zero_loop(L,1)
    print(f'PASS: {normal_count} one-minus normalization checks; {seam_count} canonical cases (even L=4,...,200), plus both top-sector and one-zero seam cycles.')

if __name__=='__main__': main()
