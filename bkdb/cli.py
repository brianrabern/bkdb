"""bkdb command line.  python -m bkdb.cli <command> ..."""
import argparse, json, sys, socket
from . import db, ingest, verify, census, graphs as gr

def main(argv=None):
    p = argparse.ArgumentParser(prog='bkdb'); p.add_argument('--db', default=db.DEFAULT)
    sp = p.add_subparsers(dest='cmd', required=True)
    sp.add_parser('stats')
    v = sp.add_parser('verify'); v.add_argument('--limit', type=int)
    l = sp.add_parser('lookup'); l.add_argument('g6')
    k = sp.add_parser('kills', help='does G contain a reducible configuration?'); k.add_argument('g6'); k.add_argument('--sources', nargs='*')
    c = sp.add_parser('census-rerun'); c.add_argument('src'); c.add_argument('dst'); c.add_argument('--sources', nargs='*'); c.add_argument('--desc', default='')
    cl = sp.add_parser('claims'); cl.add_argument('--status')
    sp.add_parser('export', help='dump job results to data/results/*.jsonl (commit these)')
    sp.add_parser('build', help='rebuild bk.sqlite from data/')
    lb = sp.add_parser('library', help='write the d-1 reducibility library as graph6'); lb.add_argument('--out', required=True)
    a = p.parse_args(argv); con = db.connect(a.db)
    if a.cmd == 'stats':
        q = lambda s: con.execute(s).fetchall()
        print('graphs:', q('SELECT count(*) n FROM graphs')[0]['n'])
        for r in q('''SELECT s.slug, c.rule, c.method, c.verdict, count(*) n, sum(c.verified IS NOT NULL) v FROM configs c
                      JOIN sources s ON s.id=c.source_id GROUP BY 1,2,3,4 ORDER BY 1'''):
            print('  config %-34s %-9s %-16s %-13s %6d  verified %d' % tuple(r))
        for r in q('''SELECT c.slug, sum(m.status='survives') s, count(*) n FROM censuses c JOIN census_members m ON m.census_id=c.id GROUP BY c.id'''):
            print('  census %-34s survives %d / %d' % tuple(r))
        for r in q('SELECT slug,result,summary FROM runs ORDER BY slug'): print('  run %-14s %-8s %s' % tuple(r))
        for r in q('SELECT status, count(*) FROM claims GROUP BY 1'): print('  claims %-18s %d' % tuple(r))
    elif a.cmd == 'verify':
        ok, bad, fails = verify.verify_at(con, a.limit, lambda i, n: print(f'  {i}/{n}', flush=True))
        print('AT certificates verified:', ok, ' FAILED:', bad)
        ok2, bad2 = verify.verify_bad_assignments(con); bad += bad2
        print('bad-assignment certificates verified:', ok2, ' FAILED:', bad2)
        for f in fails[:20]: print('   FAIL', f)
        sys.exit(1 if bad else 0)
    elif a.cmd == 'lookup':
        gid, _ = db.GraphStore(con).get(gr.from_g6(a.g6), insert=False)
        if gid is None: print('not in database'); return
        for r in con.execute('SELECT c.*, s.slug src FROM configs c JOIN sources s ON s.id=c.source_id WHERE graph_id=?', (gid,)):
            print(dict(r))
        for r in con.execute('SELECT c.slug, m.status FROM census_members m JOIN censuses c ON c.id=m.census_id WHERE graph_id=?', (gid,)):
            print('census', dict(r))
    elif a.cmd == 'kills':
        lib = db.library(con, sources=a.sources); hit = lib.find_in(gr.from_g6(a.g6))
        print('library', lib.fingerprint, lib.n, 'configs ->', 'KILLED by config %d on vertices %s' % hit if hit else 'no reducible configuration found')
    elif a.cmd == 'census-rerun':
        lib = db.library(con, sources=a.sources)
        n, s = census.rerun(con, a.src, a.dst, a.desc or 'rerun of %s with library %s' % (a.src, lib.fingerprint), lib,
                            progress=lambda i, n: print(f'  {i}/{n}', flush=True))
        print(f'{a.dst}: {s} of {n} survive (library {lib.fingerprint}, {lib.n} configs)')
    elif a.cmd == 'export':
        from . import results; print(results.export(con))
    elif a.cmd == 'build':
        con.close(); from . import build; build.main()
    elif a.cmd == 'library':
        lib = db.library(con); g = [H for b in lib.idx.values() for _, H in b]
        open(a.out, 'w').write(''.join(gr.to_g6(H) + '\n' for H in g)); print(a.out, len(g), 'graphs, library', lib.fingerprint)
    elif a.cmd == 'claims':
        q = 'SELECT slug,status,statement FROM claims' + (' WHERE status=?' if a.status else '') + ' ORDER BY status,slug'
        for r in con.execute(q, (a.status,) if a.status else ()): print('[%s] %s: %s' % (r['status'], r['slug'], r['statement']))

if __name__ == '__main__': main()
