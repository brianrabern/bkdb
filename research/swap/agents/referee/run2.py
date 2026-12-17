#!/usr/bin/env python3
"""Round 2 driver.  python3 run2.py named | random SEED COUNT NMAX | struct SEED COUNT | random9 SEED COUNT
For every (graph, r) and every 2-part index t (deduplicated when r is symmetric in the 2-parts):
  enum  -> MIN (sigma-minimum)          -> test2(pi=False): S, T1, T2, T4a + how often C1 / L2pi fail without size-first
  enum2 -> PiS (|S_t| max, then sigma)  -> test2(pi=True):  L4(1), L1, C1, F6 by direction, L2pi, T4a, S, T1, T2, ROT
and the comparison sigma_pi vs sigma_min, PiS subset of MIN or not."""
import sys, os, json, random, subprocess, collections, time
import networkx as nx
import check, run, check2
from check import Inst, enum
from check2 import test2, STATS2

def enum2(inst, t, tmp='/tmp/referee'):
    os.makedirs(tmp, exist_ok=True); fn = os.path.join(tmp, 'h_%d.txt' % os.getpid())
    with open(fn, 'w') as f:
        f.write('%d %d\n' % (inst.n, len(inst.edges))); [f.write('%d %d\n' % e) for e in inst.edges]
    out = subprocess.run([os.path.join(check.HERE, 'enum2'), fn, str(t)] + [str(x) for x in inst.r], capture_output=True, text=True).stdout
    lines = out.splitlines(); head = lines[0].split()
    if head[0] != 'S': raise ValueError(lines[0])
    info = dict(zip(head[1::2], map(int, head[2::2]))); curve = []; P = []
    for ln in lines[1:]:
        q = ln.split()
        if q[0] == 'C': curve.append((int(q[1]), int(q[2]), int(q[3])))
        else: P.append((int(q[1]), int(q[2]), tuple(int(x) for x in q[3:])))
    return info, curve, P

ROWS = []; TH = {True: collections.Counter(), False: collections.Counter()}; TV = {True: collections.Counter(), False: collections.Counter()}
TX = {True: collections.Counter(), False: collections.Counter()}
def one(name, G, r, verbose=True):
    n = G.number_of_nodes(); edges = sorted(tuple(sorted(e)) for e in G.edges())
    inf = check.info(n, edges)
    if not inf['vertex_critical'] or inf['chi'] != sum(r) + 1: return
    inst = Inst(n, edges, r, name); head, MIN = enum(inst); MINSET = set((v, S) for v, _, S in MIN)
    ts = [i for i in range(len(r)) if r[i] == 2][:1] if True else None      # the 2-parts are interchangeable when several: one index suffices up to relabelling
    # (if r has several 2-parts they all have r = 2 and the family of admissible partitions is symmetric under swapping them)
    for t in ts:
        t0 = time.time(); info2, curve, PI = enum2(inst, t)
        row = dict(name=name, n=n, chi=inf['chi'], maxdeg=inf['maxdeg'], r=r, t=t, sigma_min=info2['sigma_min'], sigma_pi=info2['sigma_pi'], maxsize=info2['maxsize'],
                   MIN=len(MIN), PiS=len(PI), PiS_in_MIN=sum(1 for v, _, S in PI if (v, S) in MINSET), curve=curve,
                   MIN_sizes=sorted(collections.Counter(check.pc(S[t]) for _, _, S in MIN).items()))
        for pi, P in ((True, PI), (False, MIN)):
            hyp, viol, ex, extra = test2(inst, P, t, pi=pi)
            row['pi' if pi else 'min'] = dict(hyp=dict(hyp), viol=dict(viol), extra=dict(extra))
            TH[pi].update(hyp); TV[pi].update(viol); TX[pi].update(extra)
            for key, lst in ex.items():
                for e in lst: print('  VIOLATION [%s] %s in %s r=%s edges=%s :: %s' % ('Pi' if pi else 'sigma-min', key, name, r, edges, json.dumps(e)))
        ROWS.append(row)
        if verbose:
            print('%-14s n=%2d chi=%d D=%2d r=%-6s t=%d | sigma_min=%d sigma_pi=%d maxsize=%d | MIN=%d PiS=%d PiS∩MIN=%d | sizes in MIN %s | %.1fs' % (
                name, n, inf['chi'], inf['maxdeg'], ''.join(map(str, r)), t, row['sigma_min'], row['sigma_pi'], row['maxsize'], row['MIN'], row['PiS'], row['PiS_in_MIN'], row['MIN_sizes'], time.time() - t0))
            sys.stdout.flush()

def totals(tag):
    print('\n== TOTALS %s: %d (graph, r, t) instances ==' % (tag, len(ROWS)))
    cost = [x for x in ROWS if x['sigma_pi'] > x['sigma_min']]
    sub = [x for x in ROWS if x['sigma_pi'] == x['sigma_min']]
    print('  sigma_pi > sigma_min (maximising |S_t| costs sigma; PiS disjoint from MIN): %d instances' % len(cost))
    print('  sigma_pi = sigma_min (PiS is a subset of MIN): %d instances, of which PiS = MIN in %d and PiS a proper subset in %d' % (len(sub), sum(1 for x in sub if x['PiS'] == x['MIN']), sum(1 for x in sub if x['PiS'] < x['MIN'])))
    print('  partitions: MIN %d, PiS %d, PiS∩MIN %d' % (sum(x['MIN'] for x in ROWS), sum(x['PiS'] for x in ROWS), sum(x['PiS_in_MIN'] for x in ROWS)))
    for pi in (True, False):
        print('  -- tested on %s --' % ('PiS (size-first)' if pi else 'MIN (plain sigma-minimum)'))
        for k in STATS2:
            if TH[pi][k] or TV[pi][k]: print('    %-18s hypothesis held %-9d violations %d' % (k, TH[pi][k], TV[pi][k]))
        print('    extra: ' + ' '.join('%s=%d' % kv for kv in sorted(TX[pi].items())))
    json.dump(ROWS, open(os.path.join(check.HERE, 'rows2_%s.json' % tag), 'w'))

if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'named':
        for name, G, rs in run.NAMED:
            for r in rs: one(name, G, r)
        totals('named')
    elif mode == 'struct':
        seed = int(sys.argv[2]); count = int(sys.argv[3])
        for name, G, chi in run.gen_struct(seed, count):
            for rv in run.rvecs(chi - 1, 3):
                if max(rv) >= 3: one(name, G, rv, verbose=False)
        totals('struct_%d' % seed)
    elif mode == 'random':
        seed = int(sys.argv[2]); count = int(sys.argv[3]); nmax = int(sys.argv[4])
        rnd = random.Random(seed); seen = set(); done = 0
        while done < count:                              # same generator as run.py 'random'
            n0 = rnd.randint(9, nmax + 2); p = rnd.choice([0.4, 0.5, 0.6, 0.7, 0.8, 0.85, 0.9])
            G0 = nx.gnp_random_graph(n0, p, seed=rnd.randint(0, 10**9))
            k, edges = run.crit_sub(n0, sorted(tuple(sorted(e)) for e in G0.edges()))
            if k < 7 or k > nmax: continue
            G = nx.Graph(); G.add_nodes_from(range(k)); G.add_edges_from(edges)
            chi = check.info(k, edges)['chi']
            if chi < 5 or nx.density(G) == 1: continue
            key = nx.weisfeiler_lehman_graph_hash(G)
            if key in seen: continue
            seen.add(key); done += 1
            for r in run.rvecs(chi - 1, 3 if k > 11 else 4): one('rnd%d_%d(n%d)' % (seed, done, k), G, r, verbose=False)
        totals('random_%d' % seed)
