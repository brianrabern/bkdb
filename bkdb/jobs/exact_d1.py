"""Overnight job: exact d1-choosability of census survivors (and optionally their 8-9 vertex induced subgraphs).

    python3 -m bkdb.jobs.exact_d1 --census deg9-nbhd-omega5-v2 --budgets 20000 200000 2000000 --workers 8 [--subgraphs]

Results go into bkdb:
  * choosable      -> configs(verdict=reducible,     method=exact-choosable, source=ours-exact-d1)
  * not choosable  -> configs(verdict=not-reducible, method=bad-assignment,  cert={"L": bad lists})  (checkable)
  * budget         -> attempts table; re-running escalates to the next budget.
Resumable: graphs already settled, or already tried at a budget, are skipped.  Ctrl-C safe (results commit as they arrive).
"""
import argparse, json, time, itertools, multiprocessing as mp, os
from .. import db, graphs as gr, choose

SRC = 'ours-exact-d1'

def work(args):
    gid, g6, budget = args
    G = gr.from_g6(g6); f = {v: G.degree(v) - 1 for v in G}; t = time.time()
    res, x = choose.choosable(G, f, maxit=budget)
    return gid, budget, res, (x if res == 'not' else None), time.time() - t

def settled(con, gid):
    return con.execute("SELECT 1 FROM configs c JOIN sources s ON s.id=c.source_id WHERE c.graph_id=? AND c.rule='d-1' AND s.slug=?", (gid, SRC)).fetchone() is not None

def candidates(con, census, subgraphs):
    rows = con.execute('''SELECT g.id, g.g6 FROM census_members m JOIN censuses c ON c.id=m.census_id JOIN graphs g ON g.id=m.graph_id
                          WHERE c.slug=? AND m.status='survives' ORDER BY g.m, g.id''', (census,)).fetchall()
    out = [(r['id'], r['g6']) for r in rows]
    if subgraphs:
        gs = db.GraphStore(con); seen = {gid for gid, _ in out}
        for _, g6 in list(out):
            G = gr.from_g6(g6)
            for k in (9, 8):
                for S in itertools.combinations(sorted(G), k):
                    H = G.subgraph(S)
                    if min(d for _, d in H.degree()) < 3: continue
                    gid, _ = gs.get(H)
                    if gid not in seen: seen.add(gid); out.append((gid, gr.to_g6(H)))
        con.commit()
    return out

def main():
    p = argparse.ArgumentParser(); p.add_argument('--census', required=True); p.add_argument('--budgets', type=int, nargs='+', default=[20000, 200000])
    p.add_argument('--workers', type=int, default=max(1, os.cpu_count() - 2)); p.add_argument('--subgraphs', action='store_true')
    p.add_argument('--shard', default='0/1', help='i/n: this machine takes graphs whose stable key hashes to i mod n')
    a = p.parse_args(); con = db.connect(); t0 = time.time()
    sid = db.source(con, SRC, 'computation-job', 'bkdb/jobs/exact_d1.py (2QBF CEGAR, palette n-1)', 'exact d1-choosability; bad assignments stored as certificates')
    cands = candidates(con, a.census, a.subgraphs)
    si, sn = map(int, a.shard.split('/'))
    if sn > 1:
        import hashlib
        cands = [(gid, g6) for gid, g6 in cands if int(hashlib.sha1(gr.ckey(gr.from_g6(g6)).encode()).hexdigest(), 16) % sn == si]
    print(len(cands), 'candidate graphs (shard %s)' % a.shard, flush=True)
    tally = {'choosable': 0, 'not': 0, 'budget': 0}
    for budget in a.budgets:
        todo = [(gid, g6, budget) for gid, g6 in cands if not settled(con, gid) and
                not con.execute("SELECT 1 FROM attempts WHERE graph_id=? AND rule='d-1' AND method='exact' AND budget>=?", (gid, budget)).fetchone()]
        print(f'budget {budget}: {len(todo)} to run', flush=True)
        with mp.Pool(a.workers) as pool:
            for i, (gid, b, res, L, secs) in enumerate(pool.imap_unordered(work, todo, chunksize=1)):
                if res == 'choosable': db.add_config(con, gid, 'd-1', 'reducible', 'exact-choosable', sid, cert={'budget': b})
                elif res == 'not': db.add_config(con, gid, 'd-1', 'not-reducible', 'bad-assignment', sid, cert={'L': {str(v): c for v, c in L.items()}})
                con.execute('INSERT OR REPLACE INTO attempts VALUES(?,?,?,?,?,?,?)', (gid, 'd-1', 'exact', b, res, secs, db.now()))
                if res != 'budget' or budget == a.budgets[-1]: tally[res] += 1
                if i % 20 == 0:
                    con.commit(); print(f'  [{budget}] {i+1}/{len(todo)}  choosable {tally["choosable"]}  not {tally["not"]}  ({time.time()-t0:.0f}s)', flush=True)
        con.commit()
    summ = f'{len(cands)} candidates from {a.census}{" +subgraphs" if a.subgraphs else ""}: choosable {tally["choosable"]}, not {tally["not"]}, unresolved {tally["budget"]}'
    print(summ, flush=True)
    db.record_run(f'exact-d1-{a.census}{"-sub" if a.subgraphs else ""}-shard{si}of{sn}', __file__, 'done', summ, ' '.join(map(str, a.budgets)), seconds=time.time() - t0)
    from .. import results; print('exported to data/results:', results.export(con), flush=True)

if __name__ == '__main__': main()
