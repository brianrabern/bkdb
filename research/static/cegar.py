"""CEGAR on top of static.py: solve, look for an induced d1-AT catalogue graph (data/catalogue/d1AT_minimal_6to9.g6,
11,604 graphs, sound reducible configurations) or a K6 among the named vertices, forbid that labelled pattern, repeat.
usage: python3 cegar.py [M=32] [LEVEL=2] [ROUNDS=40] [TL=300] [OPTS=..] [OUT=wit.json]
Ends with CLEAN (a witness with no catalogue graph and no K6), UNSAT, or the round limit."""
import sys, os, json, time, itertools, networkx as nx
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'pathclub'))
import cat, static
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..')
C = set(); minE = {}
for l in open(os.path.join(ROOT, 'data', 'catalogue', 'd1AT_minimal_6to9.g6')):
    l = l.strip()
    if l:
        g = nx.from_graph6_bytes(l.encode()); C.add(cat.cert(g)); n = g.number_of_nodes()
        minE[n] = min(minE.get(n, 99), g.number_of_edges())
cat.CAT, cat.MINE = C, minE

def bad_sets(w, limit=40):
    M = len(w['part']); G = nx.Graph(); G.add_nodes_from(range(M)); G.add_edges_from(w['edges'])
    out = [sorted(c)[:6] for c in nx.find_cliques(G) if len(c) >= 6]
    return out + cat.find_all(G, 6, 9, limit)

if __name__ == '__main__':
    a = dict(x.split('=') for x in sys.argv[1:])
    opts = tuple(a['OPTS'].split(',')) if a.get('OPTS') else ()
    R = tuple(int(x) for x in a.get('R', '3,3,2').split(','))
    m, X = static.build(M=int(a.get('M', 32)), R=R, DELTA=int(a.get('DELTA', 9)), L=int(a.get('L', 5)), LEVEL=int(a.get('LEVEL', 2)), opts=opts)
    E = X['E']; nogoods = 0; t0 = time.time()
    NG = a.get('NG')                               # optional file of earlier nogoods (resume)
    def add(pat):
        m.AddBoolOr([E[i, k].Not() if v else E[i, k] for i, k, v in pat])
    if NG and os.path.exists(NG):
        for l in open(NG): add(json.loads(l)); nogoods += 1
    for rnd in range(int(a.get('ROUNDS', 40))):
        r, w = static.solve(m, X, tl=float(a.get('TL', 300)))
        if not w: print('round', rnd, r, 'nogoods', nogoods, f'{time.time()-t0:.0f}s', flush=True); break
        bad = bad_sets(w)
        print('round', rnd, 'SAT; reducible/K6 sets found:', len(bad), 'nogoods', nogoods, f'{time.time()-t0:.0f}s', flush=True)
        if not bad:
            json.dump(w, open(a.get('OUT', 'clean_wit.json'), 'w')); print('CLEAN witness written'); break
        es = set(map(tuple, w['edges']))
        for S in bad:
            pat = [(i, k, (i, k) in es) for i, k in itertools.combinations(sorted(S), 2)]
            add(pat); nogoods += 1
            if NG: open(NG, 'a').write(json.dumps(pat) + '\n')
