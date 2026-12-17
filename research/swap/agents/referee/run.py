#!/usr/bin/env python3
"""Driver: named vertex-critical graphs + random vertex-critical graphs; prints one table per (graph, r) and totals.
Usage: python3 run.py named | random [SEED COUNT] | control | crosscheck"""
import sys, os, json, random, subprocess, collections, itertools, time
import networkx as nx
import check
from check import Inst, enum, info, test, STATS

def relabel(G): return nx.convert_node_labels_to_integers(G)
def J(*Gs):
    H = Gs[0]
    for X in Gs[1:]: H = nx.join(relabel(H), relabel(X)) if False else nx.complement(nx.disjoint_union(nx.complement(relabel(H)), nx.complement(relabel(X))))
    return relabel(H)
C = nx.cycle_graph; K = nx.complete_graph
def lex(G, H): return relabel(nx.lexicographic_product(G, H))
moser = nx.Graph([(0,1),(0,2),(1,2),(1,3),(2,3),(0,4),(0,5),(4,5),(4,6),(5,6),(3,6)])
def blow(sizes):                      # blow-up of the cycle C_len(sizes): classes are cliques, consecutive classes joined
    G = nx.Graph(); cls = []; k = 0
    for a in sizes: cls.append(list(range(k, k + a))); k += a
    G.add_nodes_from(range(k))
    for i, c in enumerate(cls):
        G.add_edges_from(itertools.combinations(c, 2)); d = cls[(i + 1) % len(cls)]
        G.add_edges_from((a, b) for a in c for b in d)
    return G
NAMED = [
 ('K6', K(6), [(3,2)]),
 ('K9', K(9), [(3,3,2)]),
 ('C5vK3', J(C(5), K(3)), [(3,2), (2,2,1)]),
 ('C5vC5', J(C(5), C(5)), [(3,2), (2,2,1)]),
 ('C7vK3', J(C(7), K(3)), [(3,2), (2,2,1)]),
 ('C7vC5', J(C(7), C(5)), [(3,2), (2,2,1)]),
 ('C7vC7', J(C(7), C(7)), [(3,2), (2,2,1)]),
 ('C9vC5', J(C(9), C(5)), [(3,2), (2,2,1)]),
 ('MoservK2', J(moser, K(2)), [(3,2), (2,2,1)]),
 ('Grotzsch', relabel(nx.mycielskian(C(5))), [(2,1)]),
 ('Chvatal', relabel(nx.chvatal_graph()), [(2,1)]),
 ('Myc(C7)', relabel(nx.mycielskian(C(7))), [(2,1)]),
 ('GrotzschvK2', J(nx.mycielskian(C(5)), K(2)), [(3,2), (2,2,1)]),
 ('GrotzschvK3', J(nx.mycielskian(C(5)), K(3)), [(3,2,1), (2,2,2), (4,2)]),
 ('C5[K2]', lex(C(5), K(2)), [(2,2), (2,1,1)]),
 ('C7[K2]', lex(C(7), K(2)), [(2,2), (2,1,1)]),
 ('C5vC5vK1', J(C(5), C(5), K(1)), [(3,2,1), (2,2,2), (4,2)]),
 ('C7vC5vK1', J(C(7), C(5), K(1)), [(3,2,1), (2,2,2), (4,2)]),
 ('C5vK4', J(C(5), K(4)), [(3,2,1), (2,2,2), (4,2)]),
 ('C5vC5vK2', J(C(5), C(5), K(2)), [(3,2,2), (3,3,1), (4,2,1), (5,2)]),
 ('C5[K3]', lex(C(5), K(3)), [(3,2,2), (4,2,1), (5,2)]),
 ('C5vC5vK3', J(C(5), C(5), K(3)), [(3,3,2)]),
 ('C7vC5vK3', J(C(7), C(5), K(3)), [(3,3,2)]),
 ('C5vK6', J(C(5), K(6)), [(3,3,2)]),
 ('MoservK5', J(moser, K(5)), [(3,3,2)]),
 ('GrotzschvK5', J(nx.mycielskian(C(5)), K(5)), [(3,3,2)]),
 ('C5vC5vC5', J(C(5), C(5), C(5)), [(3,3,2)]),
 ('C5[22221]', blow([2,2,2,2,1]), [(2,2), (2,1,1)]),                       # chi = Delta = 5
 ('C5[22221]vK2', J(blow([2,2,2,2,1]), K(2)), [(3,2,1), (2,2,2), (4,2)]),
 ('C5[22221]vC5', J(blow([2,2,2,2,1]), C(5)), [(3,2,2), (4,2,1), (5,2)]),
 ('C5[22221]vK4', J(blow([2,2,2,2,1]), K(4)), [(3,3,2)]),
 ('C5[22221]vC5vK1', J(blow([2,2,2,2,1]), C(5), K(1)), [(3,3,2)]),
 ('C5[22223]', blow([2,2,2,2,3]), [(3,2), (2,2,1)]),                       # chi = Delta = 6
 ('C5[32323]', blow([3,2,3,2,3]), [(3,2,1), (2,2,2), (4,2)]),              # chi = Delta = 7
 ('C5[33332]', blow([3,3,3,3,2]), [(3,2,1), (2,2,2), (4,2)]),
 ('C5[K2]vK2', J(lex(C(5), K(2)), K(2)), [(3,2,1), (2,2,2), (4,2)]),
 ('C5[22223]vK1', J(blow([2,2,2,2,3]), K(1)), [(3,2,1), (2,2,2), (4,2)]),
 ('C5[K2]vC5', J(lex(C(5), K(2)), C(5)), [(3,2,2), (4,2,1), (5,2)]),
 ('C5[32323]vK1', J(blow([3,2,3,2,3]), K(1)), [(3,2,2), (4,2,1), (5,2)]),
 ('C5[K2]vK4', J(lex(C(5), K(2)), K(4)), [(3,3,2)]),
 ('C5[22223]vK3', J(blow([2,2,2,2,3]), K(3)), [(3,3,2)]),
 ('C5[32323]vK2', J(blow([3,2,3,2,3]), K(2)), [(3,3,2)]),
 ('C5[K2]vC5vK1', J(lex(C(5), K(2)), C(5), K(1)), [(3,3,2)]),
 ('C5[22223]vC5', J(blow([2,2,2,2,3]), C(5)), [(3,3,2)]),
 ('C5[43433]', blow([4,3,4,3,3]), [(3,3,2)]),                              # chi = 9, Delta = 10, n = 17
 ('C5[K3]vK1', J(lex(C(5), K(3)), K(1)), [(3,3,2)]),
]
def rvecs(k, maxparts=4):
    out = []
    def rec(rem, mx, cur):
        if rem == 0:
            if 2 in cur and 2 <= len(cur) <= maxparts: out.append(tuple(cur))
            return
        for x in range(min(rem, mx), 0, -1): rec(rem - x, x, cur + [x])
    rec(k, k, []); return out

TOT_H = collections.Counter(); TOT_V = collections.Counter(); TOT_X = collections.Counter(); ROWS = []
def one(name, G, r, verbose=True):
    n = G.number_of_nodes(); edges = sorted(tuple(sorted(e)) for e in G.edges())
    inf = info(n, edges)
    if not inf['vertex_critical'] or inf['chi'] != sum(r) + 1:
        print('SKIP %s r=%s: chi=%d critical=%d' % (name, r, inf['chi'], inf['vertex_critical'])); return None
    inst = Inst(n, edges, r, name); t0 = time.time()
    head, P = enum(inst)
    hyp, viol, ex, extra = test(inst, P)
    row = dict(name=name, n=n, m=len(edges), chi=inf['chi'], maxdeg=inf['maxdeg'], r=r, admissible=head['admissible'],
               sigma_min=head['sigma_min'], MIN=extra['MIN'], CMIN=extra['CMIN'], c_min=extra['c_min'],
               c_max_in_MIN=extra['c_max_in_MIN'], hyp=dict(hyp), viol=dict(viol), extra=dict(extra), secs=round(time.time() - t0, 1))
    ROWS.append(row); TOT_H.update(hyp); TOT_V.update(viol); TOT_X.update(extra)
    if verbose:
        print('%-12s n=%2d chi=%d D=%2d r=%-10s adm=%-10d smin=%-3d MIN=%-6d CMIN=%-6d c=%d..%d  %.1fs' % (name, n, inf['chi'], inf['maxdeg'],
              ''.join(map(str, r)), head['admissible'], head['sigma_min'], extra['MIN'], extra['CMIN'], extra['c_min'], extra['c_max_in_MIN'], time.time() - t0))
        print('     hyp : ' + ' '.join('%s=%d' % (k, hyp[k]) for k in STATS if hyp[k]))
        print('     xtra: ' + ' '.join('%s=%d' % (k, v) for k, v in sorted(extra.items()) if k not in ('MIN', 'CMIN', 'c_min', 'c_max_in_MIN')))
        if sum(viol.values()): print('     VIOLATIONS: ' + ' '.join('%s=%d' % kv for kv in viol.items()))
    for key, lst in ex.items():
        for e in lst: print('  VIOLATION %s in %s r=%s edges=%s :: %s' % (key, name, r, edges, json.dumps(e)))
    sys.stdout.flush(); return row

def totals(tag):
    print('\n== TOTALS %s: %d (graph, r) instances, MIN partitions %d, CMIN partitions %d ==' % (tag, len(ROWS), sum(x['MIN'] for x in ROWS), sum(x['CMIN'] for x in ROWS)))
    for k in STATS: print('  %-12s hypothesis held %-9d violations %-5d instances(graph,r) with hyp>0: %d' % (k, TOT_H[k], TOT_V[k], sum(1 for x in ROWS if x['hyp'].get(k, 0) > 0)))
    print('  extra: ' + ' '.join('%s=%d' % kv for kv in sorted(TOT_X.items()) if kv[0] not in ('MIN', 'CMIN', 'c_min', 'c_max_in_MIN')))
    json.dump(ROWS, open(os.path.join(check.HERE, 'rows_%s.json' % tag), 'w'))

def crit_sub(n, edges, tmp='/tmp/referee'):
    os.makedirs(tmp, exist_ok=True); fn = os.path.join(tmp, 'r_%d.txt' % os.getpid())
    with open(fn, 'w') as f:
        f.write('%d %d\n' % (n, len(edges))); [f.write('%d %d\n' % e) for e in edges]
    t = subprocess.run([check.ENUM, fn, 'crit'], capture_output=True, text=True).stdout.split()
    k, m = int(t[0]), int(t[1]); return k, [(int(t[2 + 2 * i]), int(t[3 + 2 * i])) for i in range(m)]

def gen_struct(seed, count):
    """joins of small pieces with a few cross edges deleted, reduced to a vertex-critical induced subgraph"""
    rnd = random.Random(seed); seen = set(); done = 0
    pieces = [C(5), C(5), C(7), K(3), K(4), K(2), K(1), blow([2,2,2,2,1]), blow([2,2,2,2,3]), moser, K(3), C(5)]
    while done < count:
        parts = [rnd.choice(pieces) for _ in range(rnd.randint(2, 4))]
        if sum(p.number_of_nodes() for p in parts) > 17: continue
        G0 = J(*parts) if len(parts) > 1 else relabel(parts[0])
        k0 = 0; owner = {}
        for i, p in enumerate(parts):
            for u in range(k0, k0 + p.number_of_nodes()): owner[u] = i
            k0 += p.number_of_nodes()
        pdel = rnd.choice([0.0, 0.03, 0.06, 0.1, 0.15])
        G0.remove_edges_from([e for e in list(G0.edges()) if owner[e[0]] != owner[e[1]] and rnd.random() < pdel])
        k, edges = crit_sub(G0.number_of_nodes(), sorted(tuple(sorted(e)) for e in G0.edges()))
        if k < 8 or k > 16: continue
        G = nx.Graph(); G.add_nodes_from(range(k)); G.add_edges_from(edges)
        chi = info(k, edges)['chi']
        if chi < 6 or nx.density(G) == 1: continue
        key = nx.weisfeiler_lehman_graph_hash(G)
        if key in seen: continue
        seen.add(key); done += 1
        yield 'st%d_%d(n%d)' % (seed, done, k), G, chi

if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'named':
        only = sys.argv[2:] 
        for name, G, rs in NAMED:
            if only and name not in only: continue
            for r in rs: one(name, G, r)
        totals('named' if not only else 'named_subset')
    elif mode == 'random':
        seed = int(sys.argv[2]); count = int(sys.argv[3]); nmax = int(sys.argv[4]) if len(sys.argv) > 4 else 13
        rnd = random.Random(seed); seen = set(); done = 0
        while done < count:
            n0 = rnd.randint(9, nmax + 2); p = rnd.choice([0.4, 0.5, 0.6, 0.7, 0.8, 0.85, 0.9])
            G0 = nx.gnp_random_graph(n0, p, seed=rnd.randint(0, 10**9))
            k, edges = crit_sub(n0, sorted(tuple(sorted(e)) for e in G0.edges()))
            if k < 7 or k > nmax: continue
            G = nx.Graph(); G.add_nodes_from(range(k)); G.add_edges_from(edges)
            chi = info(k, edges)['chi']
            if chi < 5: continue
            if nx.density(G) == 1: continue
            key = nx.weisfeiler_lehman_graph_hash(G)
            if key in seen: continue
            seen.add(key); done += 1
            for r in rvecs(chi - 1, 3 if k > 11 else 4): one('rnd%d_%d(n%d)' % (seed, done, k), G, r, verbose=False)
        totals('random_%d' % seed)
        bychi = collections.Counter((x['chi'], x['r']) for x in ROWS)
        print('  (chi, r) instance counts:', dict(sorted(bychi.items())))
    elif mode == 'random9':                      # dense random graphs reduced to vertex-critical, chi = 9 only, r = (3,3,2) and (4,3,1)-free variants
        seed = int(sys.argv[2]); count = int(sys.argv[3]); rnd = random.Random(seed); seen = set(); done = 0
        while done < count:
            n0 = rnd.randint(13, 17); p = rnd.choice([0.75, 0.8, 0.85, 0.9])
            G0 = nx.gnp_random_graph(n0, p, seed=rnd.randint(0, 10**9))
            k, edges = crit_sub(n0, sorted(tuple(sorted(e)) for e in G0.edges()))
            if k > 16: continue
            G = nx.Graph(); G.add_nodes_from(range(k)); G.add_edges_from(edges)
            if info(k, edges)['chi'] != 9 or nx.density(G) == 1: continue
            key = nx.weisfeiler_lehman_graph_hash(G)
            if key in seen: continue
            seen.add(key); done += 1
            for r in [(3, 3, 2), (4, 2, 2), (3, 2, 2, 1)] if k <= 13 else [(3, 3, 2), (4, 2, 2)]: one('rnd9_%d_%d(n%d)' % (seed, done, k), G, r, verbose=False)
        totals('random9_%d' % seed)
    elif mode == 'control':                      # negative control: partitions with sigma = sigma_min + 1 treated as if minimum
        TH = collections.Counter(); TV = collections.Counter(); cnt = 0
        for name, G, rs in NAMED:
            if name not in sys.argv[2:]: continue
            for r in rs:
                n = G.number_of_nodes(); edges = sorted(tuple(sorted(e)) for e in G.edges()); inst = Inst(n, edges, r, name)
                head, P = enum(inst, slack=1); P1 = [p for p in P if p[1] == head['sigma_min'] + 1]
                if not P1: continue
                hyp, viol, ex, extra = test(inst, P1, treat_all_as_min=True, maxviol=0); TH.update(hyp); TV.update(viol); cnt += len(P1)
                print('%-12s r=%s  partitions with sigma_min+1: %d  violations: %s' % (name, r, len(P1), dict(viol)))
        print('CONTROL totals over %d non-minimum partitions:' % cnt)
        for k in STATS: print('  %-12s hypothesis held %-9d violations %d' % (k, TH[k], TV[k]))
    elif mode == 'control2':                     # negative control for the c tie-break: sigma-minimum partitions with c > c_min, treated as (sigma,c)-minimum
        TH = collections.Counter(); TV = collections.Counter(); cnt = 0
        for name, G, rs in NAMED:
            for r in rs:
                n = G.number_of_nodes(); edges = sorted(tuple(sorted(e)) for e in G.edges())
                inf = info(n, edges)
                if not inf['vertex_critical'] or inf['chi'] != sum(r) + 1: continue
                inst = Inst(n, edges, r, name); head, P = enum(inst)
                hyp, viol, ex, extra = test(inst, P, treat_all_as_min=True, maxviol=0, only_nonCmin=True)
                k = extra['MIN'] - extra['CMIN']
                if k == 0: continue
                TH.update(hyp); TV.update(viol); cnt += k
                print('%-12s r=%s  sigma-min partitions with c > c_min: %d  violations: %s' % (name, r, k, dict(viol)))
        print('CONTROL2 totals over %d sigma-minimum, non-c-minimum partitions:' % cnt)
        for k in ['L3', 'L3sharp', 'L4', 'L4sharp', 'C4.1', 'C4.1relaxed']: print('  %-12s hypothesis held %-9d violations %d' % (k, TH[k], TV[k]))
    elif mode == 'struct':                       # joins of small pieces with a few cross edges deleted, reduced to vertex-critical
        seed = int(sys.argv[2]); count = int(sys.argv[3])
        for name, G, chi in gen_struct(seed, count):
            for rv in rvecs(chi - 1, 3):
                if max(rv) >= 3: one(name, G, rv, verbose=False)
        totals('struct_%d' % seed)
        bychi = collections.Counter((x['chi'], x['r']) for x in ROWS)
        print('  (chi, r) instance counts:', dict(sorted(bychi.items())))
