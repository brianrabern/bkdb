#!/usr/bin/env python3
"""Round 2 proof-step checker (no minimality).  Random admissible (3,3,2)-partitions; for every tuple satisfying the
LOCAL premises a proof uses, the proof's new partition is built and its claims are verified by brute force.
  S    Lemma S: exchange x and q; admissible; sigma' - sigma = the displayed expression
  T4a  x special, N_P3(x) = {z,z'}; if z' has <= 2 neighbours in a 3-part (x removed), G gets a proper 8-colouring
  C2   hybrid (z out; x, y into P3), x !~ y: bipartite  <=>  y has no two neighbours in one component of P3 - z on opposite sides
  T2   planted pure twin with z' joined to T_x plus one further P_b-neighbour w: (P_b - x) + z' is 3-colourable,
       sigma' = sigma when d_Pb(z') = 4, and z has d_Pb(z) - 1 neighbours in P_b' and 3 in P3' (y, z2, x)
  T3   planted pure twin with N_Pb(y) = T_x: exchange x, y (z special) is admissible, a tie, and keeps all component types"""
import random, itertools, collections, sys
from swapcheck import colourable, comps, sigma, ncomp, admissible, R
import networkx as nx
cnt = collections.Counter(); bad = collections.Counter(); first = {}
def record(key, ok, **kw):
    cnt[key] += 1
    if not ok:
        bad[key] += 1; first.setdefault(key, kw)
def types(adj, parts):
    out = []
    for p in parts:
        ks = []
        for c in comps(adj, p):
            H = nx.Graph(); H.add_nodes_from(c); H.add_edges_from((a, b) for a in c for b in adj[a] if b in c and a < b)
            ks.append((len(c), H.number_of_edges(), tuple(sorted(d for _, d in H.degree()))))
        out.append(sorted(ks))
    return out
def rand_graph(rnd, n, p):
    adj = {u: set() for u in range(n)}
    for a, b in itertools.combinations(range(n), 2):
        if rnd.random() < p: adj[a].add(b); adj[b].add(a)
    return adj
def setedge(adj, a, b, on):
    (adj[a].add if on else adj[a].discard)(b); (adj[b].add if on else adj[b].discard)(a)

def generic(seed, trials):
    rnd = random.Random(seed)
    for _ in range(trials):
        n = rnd.randint(9, 13); adj = rand_graph(rnd, n, rnd.uniform(0.2, 0.5)); v = 0
        part = {u: rnd.choice([0, 0, 1, 1, 2, 2, 2]) for u in range(1, n)}
        parts = [frozenset(u for u in part if part[u] == i) for i in range(3)]
        if not admissible(adj, parts): continue
        s0 = sigma(adj, parts); P3 = parts[2]; d = lambda u, S: len(adj[u] & S)
        # Lemma S
        for q in P3:
            for x in part:
                p = part[x]
                if p == 2: continue
                dx = d(x, P3 - {q}); dq = d(q, parts[p] - {x})
                if dx <= 1 and dq <= 2:
                    np_ = [set(a) for a in parts]; np_[p].discard(x); np_[2].discard(q); np_[p].add(q); np_[2].add(x)
                    record('S admissible', admissible(adj, np_)); record('S sigma', sigma(adj, np_) - s0 == dx - d(x, parts[p]) + dq - d(q, P3))
        nb3 = adj[v] & P3
        if len(nb3) == 2:
            for z in nb3:
                (z2,) = nb3 - {z}
                # T4a: x = v special; z2 plays z'
                for i in (0, 1):
                    if d(z2, parts[i]) <= 2:
                        np_ = [set(a) for a in parts]; np_[2].discard(z2); np_[2].add(v); np_[i].add(z2)
                        record('T4a full colouring exists', admissible(adj, np_) and set().union(*np_) == set(range(n)))
                # C2 hybrid
                if d(z, P3) == 1:
                    for y in part:
                        if part[y] == 2 or v in adj[y]: continue
                        np_ = [set(a) for a in parts]; np_[part[y]].discard(y); np_[2].discard(z); np_[2].update([v, y])
                        bip = colourable(adj, np_[2], 2)
                        # two neighbours of y in one component of P3 - z on opposite sides
                        opp = False
                        for c in comps(adj, P3 - {z}):
                            nb = adj[y] & c
                            if len(nb) >= 2:
                                col = {}; start = next(iter(c)); col[start] = 0; st = [start]
                                while st:
                                    a = st.pop()
                                    for b in adj[a] & c:
                                        if b not in col: col[b] = 1 - col[a]; st.append(b)
                                if len({col[w] for w in nb}) == 2: opp = True
                        record('C2 hybrid: bipartite iff no opposite pair', bip == (not opp))
                        record('C2 hybrid: 3-parts stay colourable', colourable(adj, np_[0], 3) and colourable(adj, np_[1], 3))

def planted(seed, trials):
    rnd = random.Random(seed)
    for _ in range(trials):
        L = rnd.choice([5, 5, 7]); extra = rnd.randint(4, 8); n = L + 3 + extra
        # vertices: cycle D = 0..L-1 with z = 0 (special), y = 1, z' = 2, ..., z2 = L-1 ; x, m, m' = L, L+1, L+2 ; extras
        z, y, zp, z2 = 0, 1, 2, L - 1; x, m, mp = L, L + 1, L + 2
        adj = rand_graph(rnd, n, rnd.uniform(0.2, 0.5)); part = {}
        for u in range(1, L): part[u] = 2
        for u in (x, m, mp): part[u] = 1
        for u in range(L + 3, n): part[u] = rnd.choice([0, 0, 1, 1, 2])
        # cycle edges exactly; D is a full component of P3 + z
        for a, b in itertools.combinations(range(L), 2): setedge(adj, a, b, (b - a) in (1, L - 1))
        for u in range(L + 3, n):
            if part[u] == 2:
                for c in range(L): setedge(adj, u, c, False)
                setedge(adj, u, x, False)
        for c in range(L): setedge(adj, x, c, c in (z, y, zp))                   # pure twin
        for a, b in ((x, m), (x, mp), (m, mp)): setedge(adj, a, b, True)
        for u in range(L + 3, n):
            if part[u] == 1:
                for c in (x, m, mp): setedge(adj, u, c, False)                  # T_x is a full component of P_b
        mode = rnd.choice(['T2', 'T3'])
        pb_other = [u for u in range(L + 3, n) if part[u] == 1]
        if mode == 'T2':
            if not pb_other: continue
            w = rnd.choice(pb_other)
            for u in pb_other: setedge(adj, zp, u, u == w)
            setedge(adj, zp, m, True); setedge(adj, zp, mp, True)
        else:
            for u in pb_other: setedge(adj, y, u, False)
            setedge(adj, y, m, True); setedge(adj, y, mp, True)
        parts = [frozenset(u for u in part if part[u] == i) for i in range(3)]   # partition of V - z
        if not admissible(adj, parts): continue
        s0 = sigma(adj, parts); d = lambda u, S: len(adj[u] & S)
        if mode == 'T2':
            np_ = [set(a) for a in parts]; np_[1].discard(x); np_[2].discard(zp); np_[1].add(zp); np_[2].add(x)
            record('T2 (P_b - x) + z\' is 3-colourable', colourable(adj, np_[1], 3))
            record('T2 P3 - z - z\' + x is bipartite', colourable(adj, np_[2], 2))
            record('T2 sigma tie (d_Pb(z\') = 4)', sigma(adj, np_) == s0 and d(zp, parts[1]) == 4)
            record('T2 z has d_Pb(z) - 1 nbrs in P_b\' and exactly {y, z2, x} in P3\'', d(z, np_[1]) == d(z, parts[1]) - 1 and adj[z] & np_[2] == {y, z2, x})
        else:
            np_ = [set(a) for a in parts]; np_[1].discard(x); np_[2].discard(y); np_[1].add(y); np_[2].add(x)
            record('T3 exchange admissible', admissible(adj, np_))
            record('T3 sigma tie', sigma(adj, np_) == s0)
            record('T3 same component types and c', types(adj, parts) == types(adj, np_))
            record('T3 y is a pure twin of x afterwards', adj[y] & (np_[2] | {z}) == {z, x, zp} and adj[y] & np_[1] == {m, mp})
if __name__ == '__main__':
    T = int(sys.argv[1]) if len(sys.argv) > 1 else 30000
    generic(21, T); planted(22, T)
    for k in sorted(cnt): print('%-70s instances %-7d mismatches %d' % (k, cnt[k], bad[k]))
    for k, kw in first.items(): print('FIRST MISMATCH', k, kw)
