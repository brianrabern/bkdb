"""Ledger integrity: python3 tests/test_claims.py  (exit 1 on any problem)

Checks the rules of evidence in docs/STATUS.md that a machine can check:
  * every claim has slug, statement and a status from the fixed vocabulary;
  * slugs are unique;
  * every claim slug named in `depends` exists (entries like 'census:...' / 'runs:...' are external refs);
  * every path in `files` exists in the repo;
  * a claim may not be stronger than what it depends on: nothing 'proved' rests on an
    'argued' / 'computed' / 'open' / 'conjecture' / 'unsourced' / 'retracted' claim.
"""
import json, os, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
STATUSES = {'proved', 'argued', 'computed', 'argued+computed', 'computer-verified', 'partial', 'open',
            'dead-end', 'evidence', 'conjecture', 'unsourced', 'retracted', 'known'}
WEAK = {'argued', 'computed', 'argued+computed', 'partial', 'open', 'conjecture', 'unsourced', 'retracted', 'evidence'}


def check(path=os.path.join(ROOT, 'claims.json')):
    claims = json.load(open(path))
    errs, by = [], {}
    for c in claims:
        s = c.get('slug')
        if not s or not c.get('statement') or not c.get('status'):
            errs.append('missing slug/statement/status: %r' % (s or c)); continue
        if s in by: errs.append('duplicate slug: ' + s)
        by[s] = c
        if c['status'] not in STATUSES: errs.append('%s: unknown status %r' % (s, c['status']))
        for f in c.get('files', []):
            if not os.path.exists(os.path.join(ROOT, f)): errs.append('%s: missing file %s' % (s, f))
    for s, c in by.items():
        for d in c.get('depends', []):
            if ':' in d: continue                      # external ref (census:, runs:)
            if d not in by: errs.append('%s: depends on unknown claim %s' % (s, d)); continue
            if c['status'] == 'proved' and by[d]['status'] in WEAK:
                errs.append('%s is proved but depends on %s (%s)' % (s, d, by[d]['status']))
    return claims, errs


if __name__ == '__main__':
    claims, errs = check()
    for e in errs: print('FAIL', e)
    print('%d claims, %d problems' % (len(claims), len(errs)))
    sys.exit(1 if errs else 0)
