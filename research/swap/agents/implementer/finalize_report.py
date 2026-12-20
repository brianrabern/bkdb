#!/usr/bin/env python3
"""fills the ablation paragraph and appends the case table to REPORT.md (run once, after the logs exist)."""
import json, os, re, collections
def verdicts(f):
    if not os.path.exists(f): return None
    return {r['id']: r['verdict'] for r in json.load(open(f))}
base = {r['id']: r for r in json.load(open('results.json'))}
st2 = {i: r['runs'][0]['verdict'] for i, r in base.items()}
lines = []
lines.append('**Ablations** (which families the refutations need; `abl*.log`).')
lines.append('')
lines.append('| run | cases | refuted | not refuted | changed against the full run |')
lines.append('|---|---|---|---|---|')
names = dict(lam='Lemma λ', excl='excl', c1='C1', f6='F', l6a='6a')
for k in ('lam', 'excl', 'c1', 'f6', 'l6a'):
    v = verdicts('abl2_no_%s.json' % k)
    if v is None:
        lines.append('| stage 2 without %s | (not run) | | | |' % names[k])
        continue
    if len(v) < 206:
        uns = sum(1 for x in v.values() if x == 'UNSAT')
        was = sum(1 for i in v if st2[i] == 'UNSAT')
        lines.append('| stage 2 without %s | first %d (run stopped for time) | %d | %d | of these %d, the full stage 2 refutes %d |' % (names[k], len(v), uns, len(v) - uns, len(v), was))
        continue
    uns = sum(1 for x in v.values() if x == 'UNSAT')
    ch = [i for i in v if v[i] != st2[i]]
    lines.append('| stage 2 without %s | 206 | %d | %d | %s |' % (names[k], uns, 206 - uns, (', '.join(ch[:12]) + (' …' if len(ch) > 12 else '')) or 'none'))
for f, label, ref in (('abl_Lonly.json', 'stage 2 + late only', None), ('abl_Honly.json', 'stage 2 + DO only', None),
               ('abl_3b_noexch.json', 'stage 3b without exch', None), ('abl_3b_noL.json', 'stage 3b without late', None),
               ('abl_3b_noH.json', 'stage 3b without DO', None),
               ('abl3a_no_lam.json', 'stage 3a without Lemma λ (the 11 cases it refutes)', None),
               ('abl3b_no_lam.json', 'stage 3b (DO + vm) without Lemma λ (the 4 cases)', None)):
    v = verdicts(f)
    if v is None:
        lines.append('| %s | (not run) | | | |' % label); continue
    uns = [i for i in v if v[i] == 'UNSAT']; sat = [i for i in v if v[i] != 'UNSAT']
    lines.append('| %s | %d | %d | %d | not refuted: %s |' % (label, len(v), len(uns), len(sat), ', '.join(sat) or 'none'))
lines.append('')
lines.append('**Controls** (first two entries only: every constraint at t6, t7 removed).')
lines.append('')
lines.append('| run | cases | satisfiable | infeasible |')
lines.append('|---|---|---|---|')
v = verdicts('res_control_base.json')
lines.append('| stage 2 facts | %d | %d | %d |' % (len(v), sum(1 for x in v.values() if x == 'SAT'), sum(1 for x in v.values() if x == 'UNSAT')))
allc = {}
for f in ('control_full.json', 'control_full2.json', 'control_full_I.json'):
    v = verdicts(f)
    if v: allc.update(v)
# the partial log of the interrupted run
for l in open('control_full_partial.log'):
    p = l.split()
    if p and re.match(r'^I+-\d+$', p[0]):
        allc.setdefault(p[0], [x for x in p if x in ('SAT', 'UNSAT', 'UNKNOWN')][0])
for pat in ('I', 'II', 'III'):
    ids = [i for i in allc if i.split('-')[0] == pat]
    if ids:
        lines.append('| all stage 3 facts, pattern %s: %s | %d | %d | %d |' % (pat, ', '.join(sorted(ids, key=lambda s: int(s.split('-')[1]))), len(ids),
                     sum(1 for i in ids if allc[i] == 'SAT'), sum(1 for i in ids if allc[i] == 'UNSAT')))
s = open('REPORT.md').read()
assert 'ABLATION_PLACEHOLDER' in s
s = s.replace('ABLATION_PLACEHOLDER', '\n'.join(lines))
s += open('results_table.md').read()
open('REPORT.md', 'w').write(s)
print('\n'.join(lines))
