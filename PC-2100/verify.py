"""Exact second moments for small rings; no floating-point arithmetic in the identities."""
from fractions import Fraction as F
from math import comb, log2
from itertools import product
from collections import defaultdict
import json
from pathlib import Path

def matching(n,b):
    return [((2*j+b)%n,(2*j+1+b)%n) for j in range(n//2)]

def collision(n,q,seq):
    # Backward Haar average of the computational-basis measurement operator.
    z={0:F(1)}
    for i,j in matching(n,seq[-1]):
        w=defaultdict(F); mask=(1<<i)|(1<<j)
        for x,v in z.items():
            w[x]+=v/F(q*q+1);w[x|mask]+=v/F(q*q+1)
        z=w
    for b in reversed(seq[:-1]):
        for i,j in matching(n,b):
            w=defaultdict(F); mask=(1<<i)|(1<<j)
            for x,v in z.items():
                if ((x>>i)^(x>>j))&1:
                    val=v*F(q,q*q+1);w[x&~mask]+=val;w[x|mask]+=val
                else:w[x]+=v
            z=w
    return sum(z.values())

def main():
    records=[];checks=0
    for q in [2,3,5]:
        for n in [4,6,8,10,12]:
            m=n//2;zh=F(2,q**n+1);u=F(2*q,q*q+1)
            alt=[collision(n,q,[j%2 for j in range(r)]) for r in range(1,9)]
            assert alt[0]==F(2,q*q+1)**m
            assert alt[1]==((1+u)**m+(1-u)**m)/((q*q+1)**m)
            assert all(zh<=v for v in alt) and all(a>=b for a,b in zip(alt,alt[1:]));checks+=4
            for d in range(1,9):
                mixed=sum(F(comb(d-1,r-1),2**(d-1))*alt[r-1] for r in range(1,d+1))
                assert mixed>=zh+F(1,2**(d-1))*(alt[0]-zh);checks+=1
                if n<=8 and d<=6:
                    brute=sum(collision(n,q,s) for s in product(range(2),repeat=d))/2**d
                    assert mixed==brute;checks+=1
                records.append({'q':q,'n':n,'depth':d,'collision_exact':str(mixed),'ratio':float(mixed/zh)})
    out={'exact_assertion_groups':checks,'records':records,'qubit_depth_coefficient':.5*log2(8/5),'qubit_gate_coefficient':.25*log2(8/5)}
    Path(__file__).with_name('verification.json').write_text(json.dumps(out,indent=2)); print(json.dumps({k:v for k,v in out.items() if k!='records'},indent=2))
if __name__=='__main__':main()
