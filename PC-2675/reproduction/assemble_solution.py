#!/usr/bin/env python3
"""Build the repaired private candidate with the byte-exact frozen prefix."""
from pathlib import Path
import argparse
from hashlib import sha256
import os
import re

root = Path(__file__).resolve().parent
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('--challenge', required=True, type=Path, help='separately authorized frozen Challenge.lean')
p.add_argument('--output', required=True, type=Path, help='private generated Solution.lean destination')
args = p.parse_args()
frozen = args.challenge.read_bytes()
expected = '8e58831957343b342c1d80a559b42a03c4a3365f4138c051265f6f869ec9b3f7'
if sha256(frozen).hexdigest() != expected:
    raise SystemExit('Not the exact frozen PC-2675 Challenge.lean (SHA-256 does not match).')
definitions = frozen.decode('utf-8').split(
    '\nopen PC002675 in\ntheorem rhombus_disorder_amoeba', 1)
assert len(definitions) == 2, 'Frozen target delimiter has changed'
frozen_header = definitions[1].split(' := by', 1)[0]
definitions = definitions[0]
outside, done, order = set(), set(), []
bodies = {}
forbidden = [
    r'\bdebug\.skipKernelTC\b',
    r'\bLean\.Elab\.Command\b|\belab_rules\b|\bmacro_rules\b|@\[\s*command_elab',
    r'\bimport\s+Challenge\b',
    r'@\[\s*(implemented_by|extern)\b',
    r'(?m)^\s*(axiom|sorry|admit)\b',
    r'\bsorryAx\b|\bnative_decide\b',
]
def visit(name):
    if name in done:
        return
    done.add(name)
    src = (root / 'Lean' / (name + '.lean')).read_text(encoding='utf-8') if name != 'FrozenDataOnly' else definitions
    lines = []
    for line in src.splitlines():
        imports = re.fullmatch(r'import\s+(\S+)\s*', line)
        if imports:
            imp = imports.group(1)
            if imp == 'Challenge':
                visit('FrozenDataOnly')
            elif imp.startswith('PC2675'):
                visit(imp)
            else:
                outside.add(imp)
        elif not line.startswith('#print axioms '):
            lines.append(line)
    order.append(name)
    body = '\n'.join(lines).strip()
    if name == 'PC2675SpectralSupport':
        # In ordinary separate modules these names are local, but Lean cannot
        # redeclare the same private spelling twice in one module even inside
        # distinct sections. Alpha-rename exactly the internal duplicate set.
        private_helpers = re.findall(r'(?m)^private (?:def|theorem) ([A-Za-z0-9_]+)\b', body)
        assert private_helpers == [
            'neighbors', 'card_neighbors', 'hopping_zero_outside_neighbors',
            'norm_hopping_le_one', 'hopping_column_bound', 'ae_noise_box', 'pencil_col_bound',
        ]
        for helper in private_helpers:
            body = re.sub(r'\b' + re.escape(helper) + r'\b', 'frozenSpectral_' + helper, body)
    if name == 'PC2675Final':
        assert body.count('rhombus_disorder_amoeba_exact') == 1
        body = body.replace('rhombus_disorder_amoeba_exact', 'rhombus_disorder_amoeba')
    bodies[name] = body
visit('PC2675Final')
# FrozenDataOnly originally imports Mathlib; that one pinned header supplies the
# exact authorized imports of all copied proof modules. Explicitly assert all
# observed dependency names belong to this in-memory external closure.
assert 'Mathlib' in outside and all(
    x == 'Mathlib' or x.startswith('Mathlib.') or x.startswith('Lean.') for x in outside)
# Frozen definitions are elaborated in precisely the original prefix
# environment: no prior authored declaration, local attribute, active scope,
# scanner comment, or synthetic section comes ahead of them.
assert definitions.startswith('import Mathlib\n')
order = ['FrozenDataOnly'] + [name for name in order if name != 'FrozenDataOnly']
sections = []
for i, name in enumerate(order[1:], start=1):
    sections.append(f'/- Verified construction module {name}. -/\nsection PC2675Part{i}\n'
                    + bodies[name] + f'\nend PC2675Part{i}\n')
result = definitions + '\n\n' + '\n'.join(sections).rstrip() + '\n'
assert result.encode('utf-8').startswith(definitions.encode('utf-8'))
for rule in forbidden:
    assert not re.search(rule, result), f'pre-screen rule found: {rule}'
assert len(result.encode()) <= 2_000_000
literal_target = 'theorem rhombus_disorder_amoeba'
assert result.count(literal_target + ' (') == 1
assert result.split(literal_target, 1)[1].split(' := by', 1)[0] == frozen_header
locked = 'b14e4070242c3edab92f9986bcdb3a8ada29590a44ab87978826c59db158bc8d'
if sha256(result.encode('utf-8')).hexdigest() != locked:
    raise SystemExit('Authored files do not reproduce the locked source SHA-256.')
output = args.output
os.umask(0o077)
output.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
output.write_text(result, encoding='utf-8')
print('bytes', len(result.encode()))
print('sha256', sha256(result.encode()).hexdigest())
print('merged declaration chunks', len(order))
print('final imports: Mathlib')
print('exact original target statement text: match')
print('exact frozen setup/definitions prefix bytes', len(definitions.encode('utf-8')))
print('exact frozen setup/definitions prefix sha256', sha256(definitions.encode('utf-8')).hexdigest())
print('official checker: not invoked')
print('exact authored topological order:', ', '.join(order))
print('explicit module dependencies absorbed:', ', '.join(sorted(outside)))
