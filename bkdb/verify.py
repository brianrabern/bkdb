"""Certificate checking.  AT configs get a stored witness exponent vector, checked by an independent coefficient
computation.  Results are appended to configs.verified."""
import json
from . import db, graphs as gr, at
CHECKER = 'bkdb.at.coefficient/v1'

def verify_at(con, limit=None, progress=None):
    rows = con.execute('''SELECT c.id, c.rule, c.lists, c.cert, g.g6 FROM configs c JOIN graphs g ON g.id=c.graph_id
                          WHERE c.method='AT' AND c.verdict='reducible' AND c.rule IN ('d-1','custom')
                          AND (c.verified IS NULL OR c.verified NOT LIKE ?)''', ('%' + CHECKER + '%',)).fetchall()
    if limit: rows = rows[:limit]
    ok = bad = 0; failures = []
    for i, r in enumerate(rows):
        G = gr.from_g6(r['g6']); caps = at.caps_for(G, r['rule'], json.loads(r['lists']) if r['lists'] else None)
        cert = json.loads(r['cert']) if r['cert'] else {}
        t = {int(k): v for k, v in cert['t'].items()} if 't' in cert else at.find_witness(G, caps)
        good, why = (False, 'no witness found') if t is None else at.check_witness(G, caps, t)
        if good:
            cert['t'] = {str(k): v for k, v in t.items()}; ok += 1
            con.execute('UPDATE configs SET cert=?, verified=? WHERE id=?',
                        (json.dumps(cert), json.dumps([{'checker': CHECKER, 'at': db.now(), 'detail': why}]), r['id']))
        else:
            bad += 1; failures.append((r['id'], r['g6'], why))
        if progress and i % 500 == 0: progress(i, len(rows)); con.commit()
    con.commit(); return ok, bad, failures
