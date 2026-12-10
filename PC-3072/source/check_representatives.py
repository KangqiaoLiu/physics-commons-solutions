"""Exact regression tests for the new §§2.1–2.2 derivation.
Checks labeled configurations and rational amplitude multipliers, not Lean.
"""
from fractions import Fraction
from check_seam_cut import Path, RULE, labeled
RULE[('0-0','-+-')] = Fraction(1,2)

def odd(k,z,j):
    # p=2k+1, z is total number of zeros; z>=1
    p=2*k+1; start='+'*p+'-'+'0'*z
    a=Path(j,start)
    a.move(p-1,'+-0','0+-')
    a.left(0,k)
    assert a.w=='0'+start[:-1]
    assert a.sign==(-1)**k
    a.cut(1)
    assert a.w==start and a.j==j+1
    assert labeled(a.j,a.w)==labeled(j+1,start)

def even(k,z,j):
    # p=2k, z>=2. Move the second minus right after rotating the cut.
    p=2*k; start='+'*p+'-'+'0'*z
    a=Path(j,start)
    a.move(p,'-0','0-')
    a.move(p,'0-0','-+-')
    a.cut(p+2)
    assert a.w=='-'+'0'*(z-2)+'+'*p+'-+'
    for i in range(z-2): a.move(i,'-0','0-')
    for i in range(k): a.move(z-2+2*i,'-++','++-')
    assert a.w=='0'*(z-2)+'+'*p+'--+'
    assert a.sign==Fraction((-1)**(z-1),2)
    assert '--' in a.w and a.sign!=0

if __name__=='__main__':
    counts=[0,0]
    for n in range(4,205,2):
        for p in range(n-1):
            z=n-p-1
            for j in (0,1,n-1,n+3,2*n+7):
                if p%2:
                    odd(p//2,z,j); counts[0]+=1
                elif z>=2:
                    even(p//2,z,j); counts[1]+=1
    print('PASS: odd-positive transport / even-at-least-two vanishing paths:',counts)
    print('All admissible p,z at even L=4,...,204; five cuts per representative.')
    print('Exact rational coefficients; adjacent-minus endpoint; no translation symmetry assumed.')
