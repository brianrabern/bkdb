#!/usr/bin/env python3
"""Referee round 5: random graphs (static tests of r5_core) and random move sequences under the note's rules,
generalised to parts (r_0, r_1, 2) of a (r_0 + r_1 + 3)-chromatic vertex-critical graph:
  start   the uncoloured vertex is placed in a non-P3 part where it has exactly r neighbours, and counts as moved
  S3F     P3 is entered from the active component of P_a only if no unmoved member has exactly r_b neighbours in P_b
  K2pref  when S3F fails, a member bound to a K2 component with an unmoved vertex is preferred to one bound to a longer path
  CE      canonical exit: from an active cycle the leaver is an unmoved cycle-neighbour of the latest entrant
  every vertex moves at most once
Dynamic checks ("bounded" = the vertex has degree <= r_0 + r_1 + 3, the analogue of degree 9):
  INV   every state is again size-first (in the enumerated set)
  NN    Named neighbourhood: S3F fails, m an unmoved bounded member of the sender -> exactly 2 P3-neighbours, the ends of one path
  Rb    Lemma R(b): x_j is not an unmoved member of the sender of x_{j-1}; origin parts alternate   (fresh clubs, L >= 4)
  Rc    Lemma R(c) / Parity Lemma: the entrant that exhausts a fresh club is an unmoved member of the sender of e
  C4    the first refill of the sequence is a twin move
python3 r5_dyn.py named WALKS | random SEED COUNT NMAX WALKS"""
import sys, random, collections, time
import networkx as nx
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from r5_core import Inst, static_tests, bits, pc, is_odd_cycle

def simulate(inst, PI, PISET, walks, rnd, K, viol, log=None):
    adj, r = inst.adj, inst.r; bound = sum(r) + 1
    starts = [(v, j, P) for v, P in PI for j in (0, 1) if pc(adj[v] & P[j]) == r[j]]
    if not starts: return
    for _ in range(walks):
        w, home, P = rnd.choice(starts); P = list(P); moved = 1 << w; t = 0; recs = {}; act = None; nref = 0; K['walks'] += 1; hist = []
        while True:
            A = inst.comp_of(w, P[home] | 1 << w); unm = [u for u in bits(A & ~moved)]
            if home == 2:
                if not unm:
                    K['stop: exhausted P3 cycle of length %s' % ('3' if pc(A) == 3 else '>=5')] += 1
                    if act is not None and act['fresh'] and act['L'] >= 4:
                        K['EXHAUSTED fresh path club L>=4'] += 1; e0 = act['entries'][0]; xl = act['entries'][-1]
                        K['  ... first refill twin' if act['twin1'] else '  ... first refill not twin'] += 1
                        if xl['x'] not in e0['mates']: K['Rc VIOL'] += 1; viol.append(('Rc', inst.name, r, hist))
                        viol.append(('EXHAUSTION (not a violation by itself)', inst.name, r, [inst.deg[q['x']] for q in act['entries']], hist))
                    break
                cand = [u for u in unm if adj[w] >> u & 1]
                if not cand: K['CE fallback (latest entrant has no unmoved cycle-neighbour)'] += 1; cand = unm
                opts = [(u, i) for u in cand for i in (0, 1) if pc(adj[u] & P[i]) == r[i]]
                if not opts: K['stop: no legal exit from cycle'] += 1; break
            else:
                o = 1 - home
                if not unm: K['stop: exhausted component in a non-P3 part'] += 1; break
                s3 = [u for u in unm if pc(adj[u] & P[o]) == r[o]]
                if s3: opts = [(u, o) for u in s3]
                else:
                    ent = [u for u in unm if pc(adj[u] & P[2]) == 2]
                    if not ent: K['stop: no legal move (unbounded degrees)'] += 1; break
                    def kind(u):
                        nb = adj[u] & P[2]; c = inst.comp_of((nb & -nb).bit_length() - 1, P[2])
                        return 0 if (pc(c) == 2 and c & ~moved) else 1
                    ks = {u: kind(u) for u in ent}; best = min(ks.values()); opts = [(u, 2) for u in ent if ks[u] == best]
                    for m in unm:                                  # NN
                        if inst.deg[m] > bound: K['NN skipped (unbounded member)'] += 1; continue
                        K['NN tests'] += 1; nb = adj[m] & P[2]
                        ok = pc(nb) == 2
                        if ok:
                            c = inst.comp_of((nb & -nb).bit_length() - 1, P[2])
                            ok = not (nb & ~c) and is_odd_cycle(inst, c | 1 << m)
                        if not ok: K['NN VIOL'] += 1; viol.append(('NN', inst.name, r, m, w, home, tuple(P)))
            u, i = rnd.choice(opts); t += 1; K['moves'] += 1; hist.append((u, home, i))
            if home == 2:
                act['exits'].append(u); K['exits from cycles of length %s' % ('3' if pc(A) == 3 else '>=5')] += 1
                recs[A & ~(1 << u)] = act; act = None
            if i == 2:
                nb = adj[u] & P[2]; c = inst.comp_of((nb & -nb).bit_length() - 1, P[2]); rec = recs.pop(c, None)
                ent = dict(x=u, origin=home, mates=[m for m in unm if m != u and adj[u] >> m & 1], time=t)
                if rec is None:
                    rec = dict(fresh=not (c & moved), L=pc(c), entries=[ent], exits=[], twin1=None)
                    K['entries into a never-active P3 component with %s vertices' % ('2' if pc(c) == 2 else '>=4')] += 1
                else:
                    y = rec['exits'][-1]; prev = rec['entries'][-1]; nref += 1; tw = adj[u] >> y & 1; lng = rec['L'] >= 4
                    K['refills, club with %s vertices' % ('>=4' if lng else '2')] += 1
                    if lng: K['  long refills twin' if tw else '  long refills NOT twin'] += 1
                    if len(rec['entries']) == 1: rec['twin1'] = bool(tw)
                    if nref == 1:
                        K['first refills of a sequence'] += 1
                        if lng: K['first refills of a sequence on a long club'] += 1
                        if not tw: K['C4 VIOL'] += 1; viol.append(('C4', inst.name, r, hist))
                    if rec['fresh'] and lng:
                        K['Rb tests'] += 1
                        if u in prev['mates']:
                            if inst.deg[u] <= bound: K['Rb VIOL (bounded mate refills next to its mate)'] += 1; viol.append(('Rb', inst.name, r, hist))
                            else: K['Rb: unbounded mate refills next to its mate (lemma silent)'] += 1
                        elif home == prev['origin']: K['Rb origin-alternation VIOL'] += 1; viol.append(('Rb-alt', inst.name, r, hist))
                    rec['entries'].append(ent)
                act = rec
            P[home] = (P[home] | 1 << w) & ~(1 << u); w, home = u, i; moved |= 1 << u; K['states'] += 1
            if (w, tuple(P)) not in PISET: K['INV VIOL'] += 1; viol.append(('INV', inst.name, r, hist)); break

def rvecs3(k):
    return [(a, b, 2) for a in range(1, k) for b in range(1, a + 1) if a + b + 2 == k]

def crit_sub(G, rnd):
    """vertex-critical induced subgraph with the same chromatic number, via the colourability tables of r5_core"""
    n = G.number_of_nodes()
    if n > 15: return None, 0
    big = Inst(G, (7, 2)); N = (1 << n) - 1
    chi = lambda m: next((k for k in range(0, 10) if big.col[k][m]), 99)
    k = chi(N); mask = N; order = list(range(n)); rnd.shuffle(order)
    for v in order:
        if chi(mask & ~(1 << v)) == k: mask &= ~(1 << v)
    return nx.convert_node_labels_to_integers(G.subgraph(list(bits(mask)))), k

if __name__ == '__main__':
    mode = sys.argv[1]; TOT = collections.Counter(); viol = []; rows = 0; t00 = time.time()
    def do(name, G, r, walks, rnd, verbose):
        global rows
        inst = Inst(G, r, name)
        if not inst.vertex_critical(): return
        M, smin, PI = inst.enum(); PISET = set(PI); K = collections.Counter()
        static_tests(inst, PI, K, viol, PISET)
        K['Pi-min partitions whose P3 has a path component with >= 4 vertices'] = sum(1 for v, P in PI if any(pc(c) >= 4 for c in inst.comps(P[-1])))
        if len(r) == 3: simulate(inst, PI, PISET, walks, rnd, K, viol)
        K['instances r=%s' % ''.join(map(str, r))] += 1
        TOT.update(K); rows += 1
        if verbose: print('%-16s n=%2d D=%2d r=%s Pi-min=%d :: %s' % (name, inst.n, max(inst.deg), ''.join(map(str, r)), len(PI), ' '.join('%s=%d' % kv for kv in sorted(K.items()) if 'VIOL' in kv[0] or 'EXH' in kv[0] or 'refill' in kv[0] or 'path component' in kv[0]))); sys.stdout.flush()
    if mode == 'named':
        import run, r5_static
        rnd = random.Random(5); walks = int(sys.argv[2])
        for name, G, rs in run.NAMED + r5_static.EXTRA:
            for r0 in rs:
                for r in r5_static.perms_last2(r0) if 2 in r0 else []:
                    if len(r) == 3 and G.number_of_nodes() <= 17: do(name, G, r, walks, rnd, True)
    else:
        seed, count, nmax, walks = map(int, sys.argv[2:6]); rnd = random.Random(seed); seen = set(); done = 0; tmax = float(sys.argv[6]) if len(sys.argv) > 6 else 540
        while done < count and time.time() - t00 < tmax:
            n0 = rnd.randint(8, nmax + 2); p = rnd.choice([0.3, 0.4, 0.5, 0.6, 0.7, 0.8])
            G0 = nx.gnp_random_graph(n0, p, seed=rnd.randint(0, 10**9)); G, k = crit_sub(G0, rnd)
            if G is None or k < 4 or G.number_of_nodes() > nmax or G.number_of_nodes() < 7 or nx.density(G) == 1: continue
            key = nx.weisfeiler_lehman_graph_hash(G)
            if key in seen: continue
            seen.add(key); done += 1
            for r in rvecs3(k - 1) + ([(k - 3, 2)] if k >= 4 else []): do('rnd%d_%d' % (seed, done), G, r, walks, rnd, False)
    print('== TOTALS %s: %d (graph, r) instances, %.0fs ==' % (' '.join(sys.argv[1:]), rows, time.time() - t00))
    for k in sorted(TOT): print('  %-75s %d' % (k, TOT[k]))
    print('violations and exhaustion records:', len(viol))
    for v in viol[:15]: print('  ', v)
