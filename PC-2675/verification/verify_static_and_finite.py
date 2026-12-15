#!/usr/bin/env python3
"""Independent finite sanity checks and verbatim static fidelity audit.
No checker execution. Emits only counts and hashes, never restricted task text.
"""
from itertools import product, permutations
from collections import Counter
from pathlib import Path
import argparse, datetime, hashlib, math, random, re

def sha(text):
    return hashlib.sha256(text).hexdigest()

def fidelity(candidate, frozen, expected):
    solution = candidate.read_bytes()
    official = frozen.read_bytes()
    assert sha(solution)==expected, (sha(solution),expected)
    s, q = solution.decode(), official.decode()
    marker = "\nopen PC002675 in\ntheorem rhombus_disorder_amoeba"
    body, theorem = q.split(marker,1)
    body = re.sub(r"(?m)^import Mathlib\n","",body).strip()
    assert s.count(body)==1
    assert s.count(marker)==1
    assert s.split(marker,1)[1].split(" := by",1)[0]==theorem.split(" := by",1)[0]
    assert re.findall(r"(?m)^\s*import\s+(.+)$",s)==["Mathlib"]
    code = re.sub(r"/-.*?-/", "", s, flags=re.S)
    code = re.sub(r"--[^\n]*","",code)
    for pat in (r"\b(?:sorry|admit|sorryAx|native_decide)\b",r"(?m)^\s*(?:unsafe|axiom|partial|opaque)\b",
                r"\bdebug\.skipKernelTC\b",r"\b(?:elab_rules|macro_rules)\b",
                r"@\[\s*(?:implemented_by|extern)\b"):
        assert not re.search(pat,code),pat
    assert len(solution)<2_000_000
    print("candidate bytes",len(solution),"sha256",sha(solution))
    print("frozen statement file sha256",sha(official))
    print("exact definition block & theorem-header comparison; Mathlib-only import; static forbidden-token screen: passed")

def gmul(a,b):
    return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]

def gsum(a,b):
    return a[0]+b[0],a[1]+b[1]

def gaussdet(M):
    ans=(0,0)
    n=len(M)
    for p in permutations(range(n)):
        inv=sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))
        term=(-1 if inv%2 else 1,0)
        for i,j in enumerate(p): term=gmul(term,M[i][j])
        ans=gsum(ans,term)
    return ans

def check_cofactors():
    rng=random.Random(2675)
    checked=0
    for n in range(1,7):
        for _ in range(4):
            a=[[(rng.randint(-3,3),rng.randint(-3,3)) for j in range(n)] for i in range(n)]
            shifts=[rng.randint(-5,5) for i in range(n)]
            a=[[gsum(a[i][j],(shifts[i],0)) if i==j else a[i][j] for j in range(n)] for i in range(n)]
            d=gaussdet(a)
            for i in range(n):
                minor=gaussdet([[a[j][l] for l in range(n) if l!=i] for j in range(n) if j!=i])
                for x in (-7,0,2,9):
                    b=[v[:] for v in a]
                    b[i][i]=gsum(b[i][i],(x,0))
                    assert gaussdet(b)==gsum(d,gmul((x,0),minor))
                    checked+=1
    print("Exact integer-complex onsite cofactor checks (no symmetry):",checked)

def cells(a,b,L):
    A,B=a*L,b*L
    return {((u+v)//2,(u-v)//2) for u,v in product(range(-A,A+1),range(-B,B+1)) if (u-v)%2==0}

def check_tiles():
    c=0
    for a,b,L in product(range(1,5),range(1,5),range(8)):
        A,B=a*L,b*L
        P,Q=2*A+2,2*B+2
        D=cells(a,b,L)
        assert len(D)==2*A*B+A+B+int((A-B)%2==0)
        pitch={(u,v) for u,v in product(range(-A,A+2),range(-B,B+2)) if (u-v)%2==0}
        assert len(pitch)==P*Q//2
        core={(x+y,x-y) for x,y in D}
        offsets=((1,1),(1,-1),(-1,1),(-1,-1))
        neighbor_set={(u+s,v+t) for u,v in core for s,t in offsets}
        for i,j in product((-1,0,1),repeat=2):
            if i or j:
                assert neighbor_set.isdisjoint({(u+i*P,v+j*Q) for u,v in core})
        for pitchaxis in (2,3,4):
            Lbig=L+2*pitchaxis
            # Every pitch cell hitting this inner domain has its entire rectangle in the outer domain.
            inner={(x//pitchaxis,y//pitchaxis) for x,y in D}
            for i,j in inner:
                for x,y in product((i*pitchaxis,(i+1)*pitchaxis-1),(j*pitchaxis,(j+1)*pitchaxis-1)):
                    assert abs(x+y)<=a*Lbig and abs(x-y)<=b*Lbig
        c+=1
    print("Exact parity counts, tile guard bonds, shrinking-domain corner checks:",c,"shape/scale combinations")

def check_ovals():
    rng=random.Random(741)
    cases=Counter()
    for X,Y,u,v in list(product((-2,-1,0,1,2),(-1,0,1),(-2,-.25,0,.25,2),(-2,-.25,0,.25,2))) + [
        (rng.uniform(-2,2),rng.uniform(-1,1),rng.uniform(-4,4),rng.uniform(-4,4)) for _ in range(900)]:
        A,C=2*math.cosh(u),2*math.sinh(u)
        B,D=math.cosh(v),math.sinh(v)
        y=math.acos(Y/B)
        if D<0: y=-y
        R=X+D*math.sin(y)
        assert R>=-A-2e-14
        if abs(R-A)<=2e-14:
            cases["actual root at x=0"]+=1
            assert abs(A-D*math.sin(y)-X)<=2e-14
            assert abs(B*math.cos(y)-Y)<=2e-14
        elif R<A and C==0:
            cases["actual root on a segment"]+=1
            x=math.acos(max(-1,min(1,R/A)))
            assert abs(A*math.cos(x)-D*math.sin(y)-X)<=3e-14
            assert abs(B*math.cos(y)-Y)<=3e-14
        elif R<A:
            cases["inside horizontal oval"]+=1
            assert (R/A)**2<1
        else:
            cases["inside vertical oval"]+=1
            assert D!=0
            assert (Y/B)**2+((A-X)/D)**2<1
    print("Independent finite diagnostics of the winding proof's case split:",dict(sorted(cases.items())))

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--candidate",type=Path)
    p.add_argument("--frozen",type=Path)
    p.add_argument("--expected")
    a=p.parse_args()
    print(datetime.datetime.now(datetime.timezone.utc).isoformat())
    if a.candidate is not None: fidelity(a.candidate,a.frozen,a.expected)
    check_cofactors()
    check_tiles()
    check_ovals()
    print("Diagnostics PASS; not a substitute for either the proof or the official checker.")

