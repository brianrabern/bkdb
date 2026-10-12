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

def verify_bad_assignments(con):
    """Each not-reducible certificate is a list assignment L with |L(v)| = d(v)-1 and NO proper L-colouring.
    Checked by plain backtracking (independent of the SAT solvers used to find it)."""
    import json as _j
    ok = bad = 0
    for r in con.execute("""SELECT c.id, c.cert, g.g6 FROM configs c JOIN graphs g ON g.id=c.graph_id
                            WHERE c.method='bad-assignment' AND c.verified IS NULL""").fetchall():
        G = gr.from_g6(r['g6']); L = {int(k): v for k, v in _j.loads(r['cert'])['L'].items()}
        sizes_ok = all(len(set(L[v])) == G.degree(v) - 1 for v in G)
        order = sorted(G, key=lambda v: len(L[v])); col = {}
        def bt(i):
            if i == len(order): return True
            v = order[i]
            for c in L[v]:
                if all(col.get(u) != c for u in G[v]):
                    col[v] = c
                    if bt(i + 1): return True
                    del col[v]
            return False
        good = sizes_ok and not bt(0)
        if good:
            ok += 1; con.execute('UPDATE configs SET verified=? WHERE id=?', (_j.dumps([{'checker': 'bkdb.backtrack/v1', 'at': db.now()}]), r['id']))
        else: bad += 1
    con.commit(); return ok, bad
