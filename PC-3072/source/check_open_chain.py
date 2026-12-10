#!/usr/bin/env python3
"""Exact independent checks for PROOF.md §2; not a Lean or official-checker run.
Checks left boundary equations and coefficient 2, bulk local row certificates
for both raising phases, and the actual terminating word rewrites. No dimension
calculation, no periodic-chain proof, no restricted official files.
"""
from itertools import product
from random import Random
from pathlib import Path
import json
import sympy as sp

letters = '-0+'
w2 = [''.join(w) for w in product(letters, repeat=2)]
w3 = [''.join(w) for w in product(letters, repeat=3)]
def row(words, terms):
    return sp.Matrix([[terms.get(w, 0) for w in words]])

# The literal (not reweighted) left-end allowed columns in verify.py.
Vleft = sp.Matrix.hstack(*(row(w2, d).T for d in (
    {'+0':1, '0+':-1}, {'+-':1, '00':-1}, {'++':1})))
left_d = [{'-'+a:1} for a in letters] + [{'0-':1}, {'+-':1,'00':1}]
left_rows = [row(w2,d) for d in left_d]
assert Vleft.rank() == 3
nleft = 0
for r in left_rows:
    for j in range(3):
        assert (r*Vleft)[0,j] == 0
        nleft += 1
bulk_m0 = row(w2, {'+-':1,'-+':1,'00':2})
unit_00 = row(w2, {'00':1})
unit_pm = row(w2, {'+-':1})
assert bulk_m0-left_rows[-1]-left_rows[2] == unit_00
assert left_rows[-1]-unit_00 == unit_pm
# With coefficient 1 the same argument would not prove anything.
wrong_m0 = row(w2, {'+-':1,'-+':1,'00':1})
v = Vleft[:,1]
assert (wrong_m0*v)[0] == 0 and v[w2.index('+-')] != 0
assert (bulk_m0*v)[0] == -1
print('PASS left boundary span entries:', nleft, flush=True)
print('PASS exact m=0 cancellation row identities (coefficient 2): 2', flush=True)
print('PASS coefficient-1 failure witness: 1', flush=True)

# Reconstruct the two spin-two ground constraints from the physical pair bras.
pair_ground = [{'--':1},{'-0':1,'0-':1},{'+-':1,'-+':1,'00':2},
               {'+0':1,'0+':1},{'++':1}]
def embedded(d):
    for a in letters:
        yield row(w3, {w+a:c for w,c in d.items()})
        yield row(w3, {a+w:c for w,c in d.items()})
B = sp.Matrix.vstack(*(r for d in pair_ground for r in embedded(d)))
G = sp.Matrix.hstack(*B.nullspace())
assert G.cols == 4
Q = sp.zeros(27)
for j,w in enumerate(w3):
    for i,a in enumerate(w):
        if a == '-':
            Q[w3.index(w[:i]+'+'+w[i+1:]),j] = 2*(-1)**(i+1)
# Every local relation used by OpenChain.lean and eliminate_two_zero.
pair_d = pair_ground[:3]
triple_d = [{'++-':1,'-++':-1}, {'0+-':1,'+-0':-1},
            {'0++':1,'++0':1}, {'0+0':2,'++-':1,'+-+':-1}]
rows = [r for d in pair_d for r in embedded(d)] + [row(w3,d) for d in triple_d]
nbulk=0
for sign in (1,-1):
    V=G
    for k in range(4):
        for r in rows:
            for x in r*V:
                assert x == 0
                nbulk += 1
        V=sign*Q*V
print('PASS local exact raised-space scalar equations:', nbulk, flush=True)

# Independently check each local implication against the saved integer row set.
# These rows already have exact ground/raising certificates in the prior module.
cert=json.loads(Path(__file__).with_name('local_certificate.json').read_text())
assert cert['word_order']==w3
saved=[]
for sparse in cert['rewrite_rows']:
    dense=[sp.Integer(0)]*27
    for i,c in sparse: dense[i]=sp.Rational(c)
    saved.append(tuple(dense))
saved=set(saved)|{tuple(-x for x in r) for r in saved}
assert all(tuple(r) in saved for r in rows)
print('PASS required local rows match existing certificate:',len(rows),flush=True)

# For the marked-minus induction: compare every step's replaced window with an
# actual checked relation. Keep the full original word and decrease the mark.
# For multi-zero words: the first two zeros are separated solely by pluses.
nminus=nsteps=nzero=nzsteps=nterminal=nlong=0

def kill_minus(w, pos):
    global nminus,nsteps,nterminal
    assert len(w)>=3 and w[pos]=='-'
    nminus+=1
    L=len(w)
    while pos>=2:
        old=pos
        a=w[pos-1]; b=w[pos-2]
        if a=='-':
            # R.mm, any spectator at either side; no further rewrite.
            assert w[pos-1:pos+1]=='--'
            nterminal+=1
            return
        if a=='0':
            assert w[pos-1:pos+1]=='0-'
            w=w[:pos-1]+'-0'+w[pos+1:];pos-=1
        elif b=='-':
            # Same configuration, earlier marked minus; no equality needed.
            assert w[pos-2:pos+1]=='-+-'
            pos-=2
        elif b=='+':
            assert w[pos-2:pos+1]=='++-'
            w=w[:pos-2]+'-++'+w[pos+1:];pos-=2
        else:
            assert w[pos-2:pos+1]=='0+-'
            w=w[:pos-2]+'+-0'+w[pos+1:];pos-=1
        assert len(w)==L and w[pos]=='-' and pos<old
        nsteps+=1
    assert (pos==0 and w[0]=='-') or (pos==1 and w[:2] in ('--','0-','+-'))
    nterminal+=1

def kill_zeros(w):
    global nzero,nzsteps
    assert len(w)>=3 and '-' not in w and w.count('0')>=2
    nzero+=1
    L=len(w)
    i=w.index('0'); j=w.index('0',i+1)
    while j-i>2:
        assert w[i:i+3]=='0++'
        w=w[:i]+'++0'+w[i+3:];i+=2
        assert len(w)==L and w[i]==w[j]=='0'
        nzsteps+=1
    if j-i==1:
        assert w[i:j+1]=='00'
        # Apply bulk m=0. Both other terms contain a minus.
        kill_minus(w[:i]+'+-'+w[j+1:],i+1)
        kill_minus(w[:i]+'-+'+w[j+1:],i)
    else:
        assert w[i:j+1]=='0+0'
        kill_minus(w[:i]+'++-'+w[j+1:],i+2)
        kill_minus(w[:i]+'+-+'+w[j+1:],i+1)

nwords=nallowed=0
for L in range(3,11):
    for a in product(letters, repeat=L):
        w=''.join(a);nwords+=1
        marks=[i for i,c in enumerate(w) if c=='-']
        if marks:
            for pos in marks:kill_minus(w,pos)
        elif w.count('0')>=2:
            kill_zeros(w)
        else:
            assert w=='+'*L or w=='+'*w.index('0')+'0'+'+'*(L-w.index('0')-1)
            nallowed+=1
# Deliberately long plus-only gaps and both parities, all lengths 3..256.
rng=Random(307202)
for L in range(3,257):
    for pos in (0,1,L-1,L//2):
        w='+'*pos+'-'+'+'*(L-pos-1);kill_minus(w,pos);nlong+=1
    for gap in (0,1,L-2):
        w='0'+'+'*gap+'0'+'+'*(L-gap-2);kill_zeros(w);nlong+=1
    for _ in range(5):
        w=''.join(rng.choice(letters) for _ in range(L))
        marks=[i for i,c in enumerate(w) if c=='-']
        if marks:kill_minus(w,rng.choice(marks));nlong+=1
        elif w.count('0')>=2:kill_zeros(w);nlong+=1
print('PASS exhaustive physical words, lengths 3..10:', nwords,flush=True)
print('PASS allowed support words among them:',nallowed,flush=True)
print('PASS additional long-chain paths, lengths 3..256:',nlong,flush=True)
print('PASS marked-minus derivations (incl. generated terms):',nminus,flush=True)
print('PASS marked-minus strictly decreasing steps:',nsteps,flush=True)
print('PASS marked-minus terminal constraints:',nterminal,flush=True)
print('PASS multi-zero derivations:',nzero,flush=True)
print('PASS zero-over-plus-pair rewrites:',nzsteps,flush=True)
assert nterminal==nminus
print('No Lean verification or dimension calculation performed.',flush=True)
