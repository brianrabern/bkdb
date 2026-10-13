"""Results as text in git.  Jobs write to bk.sqlite; `bkdb export` dumps everything computed by jobs into sorted JSONL
under data/results/ (diff- and merge-friendly); `bkdb build` re-imports it.  Certificates are stored with the graph6
labelling they refer to and are re-mapped onto whatever representative the target database holds."""
import json, os
from . import db, graphs as gr

RES = os.path.join(db.ROOT, 'data', 'results')
JOB_SOURCES_KIND = 'computation-job'

def _remap_cert(cert, mapping):
    if not cert: return cert
    c = dict(cert)
    if 'L' in c: c['L'] = {str(mapping[int(k)]): v for k, v in c['L'].items()}
    if 't' in c: c['t'] = {str(mapping[int(k)]): v for k, v in c['t'].items()}
    return c

def export(con):
    con.execute("UPDATE sources SET kind=? WHERE slug LIKE 'ours-exact%'", (JOB_SOURCES_KIND,)); con.commit()   # migrate v0.1 dbs
    os.makedirs(RES, exist_ok=True); n = {}
    rows = con.execute('''SELECT g.g6, c.rule, c.lists, c.verdict, c.method, c.cert, c.minimal, c.verified, s.slug, s.kind, s.ref, s.notes
                          FROM configs c JOIN graphs g ON g.id=c.graph_id JOIN sources s ON s.id=c.source_id
                          WHERE s.kind=?''', (JOB_SOURCES_KIND,)).fetchall()
    recs = sorted(json.dumps({'g6': r['g6'], 'rule': r['rule'], 'lists': r['lists'], 'verdict': r['verdict'], 'method': r['method'],
                              'cert': json.loads(r['cert']) if r['cert'] else None, 'minimal': r['minimal'],
                              'verified': json.loads(r['verified']) if r['verified'] else None,
                              'source': {'slug': r['slug'], 'kind': r['kind'], 'ref': r['ref'], 'notes': r['notes']}}, sort_keys=True) for r in rows)
    open(os.path.join(RES, 'configs.jsonl'), 'w').write('\n'.join(recs) + ('\n' if recs else '')); n['configs'] = len(recs)
    rows = con.execute('SELECT g.g6, a.* FROM attempts a JOIN graphs g ON g.id=a.graph_id').fetchall()
    recs = sorted(json.dumps({k: r[k] for k in ('g6', 'rule', 'method', 'budget', 'outcome', 'seconds', 'at')}, sort_keys=True) for r in rows)
    open(os.path.join(RES, 'attempts.jsonl'), 'w').write('\n'.join(recs) + ('\n' if recs else '')); n['attempts'] = len(recs)
    rows = con.execute('SELECT * FROM runs').fetchall()
    recs = sorted(json.dumps({k: r[k] for k in r.keys() if k != 'id'}, sort_keys=True) for r in rows)
    open(os.path.join(RES, 'runs.jsonl'), 'w').write('\n'.join(recs) + ('\n' if recs else '')); n['runs'] = len(recs)
    return n

def load(con):
    gs = db.GraphStore(con); n = {'configs': 0, 'attempts': 0, 'runs': 0}
    p = os.path.join(RES, 'configs.jsonl')
    if os.path.exists(p):
        for line in open(p):
            if not line.strip(): continue
            r = json.loads(line); s = r['source']
            sid = db.source(con, s['slug'], s['kind'], s['ref'], s['notes'])
            gid, mp = gs.get(gr.from_g6(r['g6']))
            cert = _remap_cert(r['cert'], mp)
            con.execute('''INSERT OR IGNORE INTO configs(graph_id,rule,lists,verdict,method,cert,minimal,source_id,verified)
                           VALUES(?,?,?,?,?,?,?,?,?)''', (gid, r['rule'], r['lists'], r['verdict'], r['method'],
                           json.dumps(cert) if cert else None, r['minimal'], sid, None))   # always re-verified locally by `bkdb verify`
            n['configs'] += 1
    p = os.path.join(RES, 'attempts.jsonl')
    if os.path.exists(p):
        for line in open(p):
            if not line.strip(): continue
            r = json.loads(line); gid, _ = gs.get(gr.from_g6(r['g6']))
            con.execute('INSERT OR REPLACE INTO attempts VALUES(?,?,?,?,?,?,?)', (gid, r['rule'], r['method'], r['budget'], r['outcome'], r['seconds'], r['at']))
            n['attempts'] += 1
    p = os.path.join(RES, 'runs.jsonl')
    if os.path.exists(p):
        for line in open(p):
            if not line.strip(): continue
            r = json.loads(line); cols = sorted(r)
            con.execute('INSERT OR REPLACE INTO runs(%s) VALUES(%s)' % (','.join(cols), ','.join('?' * len(cols))), [r[c] for c in cols])
            n['runs'] += 1
    con.commit(); return n
