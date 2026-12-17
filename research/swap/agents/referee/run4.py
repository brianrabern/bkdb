#!/usr/bin/env python3
"""Round 4 driver.  python3 run4.py named | struct SEED COUNT | random SEED COUNT NMAX | cross
Runs ./enum3 (streaming C++ tests on ALL admissible partitions with |S_t| maximum, any sigma) on every (graph, r) with a
2-part (t = first 2-part; 2-parts are interchangeable by relabelling) and adds up the counters.
'cross' re-implements the tests in Python on the dumped partitions of small instances and compares every counter."""
import sys, os, json, random, subprocess, collections
import networkx as nx
import check, run, check2
from check import Inst, bits, pc

def enum3(inst, t, dump=0, tmp='/tmp/referee'):
    os.makedirs(tmp, exist_ok=True); fn = os.path.join(tmp, 'k_%d.txt' % os.getpid())
    with open(fn, 'w') as f:
        f.write('%d %d\n' % (inst.n, len(inst.edges))); [f.write('%d %d\n' % e) for e in inst.edges]
    out = subprocess.run([os.path.join(check.HERE, 'enum3'), fn, str(t), str(dump)] + [str(x) for x in inst.r], capture_output=True, text=True).stdout
    head = None; K = collections.Counter(); V = []; P = []
    for ln in out.splitlines():
        q = ln.split()
        if q[0] == 'S': head = dict(zip(q[1::2], map(int, q[2::2])))
        elif q[0] == 'K': K[q[1]] = int(q[2])
        elif q[0] == 'V': V.append(ln)
        elif q[0] == 'P': P.append((int(q[1]), int(q[2]), tuple(int(x) for x in q[3:])))
    return head, K, V, P

TOT = collections.Counter(); ROWS = []; NV = 0
def one(name, G, r):
    global NV
    n = G.number_of_nodes(); edges = sorted(tuple(sorted(e)) for e in G.edges()); inf = check.info(n, edges)
    if not inf['vertex_critical'] or inf['chi'] != sum(r) + 1 or 2 not in r: return
    inst = Inst(n, edges, r, name); t = list(r).index(2)
    head, K, V, _ = enum3(inst, t)
    TOT.update(K); ROWS.append(dict(name=name, n=n, chi=inf['chi'], maxdeg=inf['maxdeg'], r=r, head=head, K=dict(K)))
    for ln in V:
        NV += 1; print('VIOLATION in %s r=%s t=%d edges=%s :: %s' % (name, r, t, edges, ln)); sys.stdout.flush()

def py_counters(inst, t, P, sp):
    """independent Python version of the enum3 tests on dumped max-size partitions"""
    adj, r, s = inst.adj, inst.r, len(inst.r); K = collections.Counter()
    for v, sig, S in P:
        cs = 'nonmin' if sig > sp else 'min'; K['partitions_maxsize_' + cs] += 1
        St = S[t]; col = check2.two_colour(inst, St)
        for x in range(inst.n):
            if x == v or St >> x & 1: continue
            K['C1_tests_' + cs] += 1; seen = {}; odd = False
            for w in bits(adj[x] & St):
                ci, c = col[w]
                if seen.setdefault(ci, c) != c: odd = True
            if not odd: K['C1_viol_' + cs] += 1
        nb = list(bits(adj[v] & St))
        if len(nb) != 2: continue
        G = inst.sub(St | 1 << v); comp = nx.node_connected_component(G, v); H = G.subgraph(comp)
        if len(comp) % 2 == 0 or any(d != 2 for _, d in H.degree()): continue
        L = len(comp); tag = '_L%s_%s' % ('9+' if L >= 9 else L, cs); K['odd_cycle_partitions' + tag] += 1
        Dm = sum(1 << u for u in comp)
        for z, zp in ((nb[0], nb[1]), (nb[1], nb[0])):
            zm = next(u for u in H[z] if u != v)
            patY = {v, z, zp}; patZ = {z, v, zm}
            for xy in range(inst.n):
                if xy == v or St >> xy & 1 or set(bits(adj[xy] & Dm)) != patY: continue
                for xz in range(inst.n):
                    if xz in (v, xy) or St >> xz & 1 or set(bits(adj[xz] & Dm)) != patZ: continue
                    ext = pc(adj[xy] & St & ~Dm) + pc(adj[xz] & St & ~Dm)
                    place = any(pc(adj[z] & S[P_] & ~(1 << xy) & ~(1 << xz)) <= r[P_] - 1 for P_ in range(s) if P_ != t)
                    kind = 'pure' if ext == 0 else ('one_extra' if ext == 1 else 'two_plus_extras')
                    key = kind + ('_applicable' if place else '_silent') + tag; K[key] += 1
                    a = adj[xy] >> xz & 1
                    if a: K[key + '_adjacent'] += 1
                    if place:
                        new = (St & ~(1 << z) & ~(1 << zp)) | 1 << v | 1 << xy | 1 << xz
                        if nx.is_bipartite(inst.sub(new)): K['groundtruth_viol'] += 1
                        if not a:
                            if ext <= 1: K['LEMMA_viol_' + kind] += 1
                            else: K['Aprime_criterion_tests' + tag] += 1
    return K

if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'cross':
        ok = bad = 0
        for name, G, rs in run.NAMED:
            for r in rs:
                n = G.number_of_nodes(); edges = sorted(tuple(sorted(e)) for e in G.edges()); inf = check.info(n, edges)
                if not inf['vertex_critical'] or inf['chi'] != sum(r) + 1 or 2 not in r: continue
                inst = Inst(n, edges, r, name); t = list(r).index(2)
                head, K, V, _ = enum3(inst, t)
                if head['count_maxsize'] > 12000: continue
                head, K, V, P = enum3(inst, t, dump=1); K2 = py_counters(inst, t, P, head['sigma_pi'])
                keys = [k for k in set(K) | set(K2) if not k.startswith('partitions_size_M-1') and not k.startswith('LEMMA_viol_criterion') and not k.startswith('CTRL_')]
                same = all(K[k] == K2[k] for k in keys)
                ok += same; bad += not same
                print('%-14s r=%-5s max-size partitions %-6d C++ and Python counters identical: %s' % (name, ''.join(map(str, r)), len(P), same))
                if not same: print('   diff', {k: (K[k], K2[k]) for k in keys if K[k] != K2[k]})
        print('cross-check: %d instances identical, %d different' % (ok, bad)); sys.exit()
    if mode == 'named':
        for name, G, rs in run.NAMED:
            for r in rs: one(name, G, r)
    elif mode == 'struct':
        for name, G, chi in run.gen_struct(int(sys.argv[2]), int(sys.argv[3])):
            for rv in run.rvecs(chi - 1, 3):
                if max(rv) >= 3: one(name, G, rv)
    elif mode == 'random':
        seed = int(sys.argv[2]); count = int(sys.argv[3]); nmax = int(sys.argv[4]); rnd = random.Random(seed); seen = set(); done = 0
        while done < count:
            n0 = rnd.randint(9, nmax + 2); p = rnd.choice([0.4, 0.5, 0.6, 0.7, 0.8, 0.85, 0.9])
            G0 = nx.gnp_random_graph(n0, p, seed=rnd.randint(0, 10**9))
            k, edges = run.crit_sub(n0, sorted(tuple(sorted(e)) for e in G0.edges()))
            if k < 7 or k > nmax: continue
            G = nx.Graph(); G.add_nodes_from(range(k)); G.add_edges_from(edges); chi = check.info(k, edges)['chi']
            if chi < 5 or nx.density(G) == 1: continue
            key = nx.weisfeiler_lehman_graph_hash(G)
            if key in seen: continue
            seen.add(key); done += 1
            for r in run.rvecs(chi - 1, 3 if k > 11 else 4): one('rnd%d_%d(n%d)' % (seed, done, k), G, r)
    tag = '_'.join(sys.argv[1:3]) if mode != 'named' else 'named'
    print('== TOTALS %s: %d (graph, r) instances, violations printed: %d ==' % (tag, len(ROWS), NV))
    for k in sorted(TOT): print('  %-55s %d' % (k, TOT[k]))
    json.dump(ROWS, open(os.path.join(check.HERE, 'rows4_%s.json' % tag), 'w'))
