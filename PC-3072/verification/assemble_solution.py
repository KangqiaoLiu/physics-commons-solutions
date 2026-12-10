#!/usr/bin/env python3
"""Build a standalone Solution.lean from the pinned official declarations and verified DAG."""
import argparse
import hashlib
import re
from pathlib import Path

ap=argparse.ArgumentParser()
ap.add_argument('--challenge', required=True, type=Path)
ap.add_argument('--source', required=True, type=Path)
ap.add_argument('--output', required=True, type=Path)
args=ap.parse_args()
raw=args.challenge.read_bytes()
assert hashlib.sha1(f'blob {len(raw)}\0'.encode() + raw).hexdigest() == '3ab01eff5d4237f266b53c1dbc24e02e4781d18b'
official, cutoff, rest=raw.decode().partition('\nopen PC003072 in\nset_option maxHeartbeats 1000000 in\ntheorem aklt_single_lift')
assert cutoff and rest.count('by sorry')==1
imports=re.compile(r'^import\s+([A-Za-z0-9_.]+)\s*$', re.M)
local={f.stem:f for f in args.source.glob('*.lean')}
seen=set()
ordered=[]
externals={'Mathlib'}
def visit(name):
    if name in seen or name=='Challenge':
        return
    seen.add(name)
    if name not in local:
        externals.add(name)
        return
    s=local[name].read_text(encoding='utf-8')
    for dep in imports.findall(s):
        visit(dep)
    ordered.append((name, imports.sub('', s).strip()))
visit('OfficialMain')
solution='\n'.join('import '+x for x in sorted(externals))+'\n\n'
solution+=imports.sub('',official).strip()+'\n\n'
for name, body in ordered:
    if name=='OfficialMain':
        body=body.replace('pc3072_verified_answer','aklt_single_lift')
    solution+=f'\n-- {name}.lean\nsection\n{body}\nend\n'
args.output.parent.mkdir(parents=True,exist_ok=True)
args.output.write_text(solution,encoding='utf-8')
assert not re.search(r'^import Challenge\b',solution,re.M)
assert len(solution.encode('utf-8')) < 2_000_000
print(f'{len(ordered)} local modules; {len(solution.encode("utf-8"))} bytes')
