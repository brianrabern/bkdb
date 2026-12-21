
import sys, itertools, time, json
from pysat.solvers import Cadical153, Glucose4
from pysat.card import CardEnc, EncType
import networkx as nx
n = 10
A = list(range(n)); Q = list(range(n, n + 3))
triples = list(itertools.combinations(range(3), 3)); pairs = list(itertools.combinations(range(3), 2))

def patterns():
    """Q-A0 adjacency patterns at n = 10 up to permuting the q's: every vertex of A0 sees 0, 1, 4 or 5 of the q's."""
    seen = set(); out = []
    for n5 in range(0, 6):
        for n4 in range(0, 11 - n5):
            for n1 in range(0, 11 - n5 - n4):
                for m in itertools.product(range(n4 + 1), repeat=5):
                    if sum(m) != n4: continue
                    for p in itertools.product(range(n1 + 1), repeat=5):
                        if sum(p) != n1: continue
                        if any(not (4 <= n5 + n4 - m[i] + p[i] <= 5) for i in range(5)): continue
                        key = (n5, tuple(sorted(zip(m, p))))
                        if key in seen: continue
                        seen.add(key); out.append((n5, n4, n1, key[1]))
    return out

def run(pat, tlimit):
    n5, n4, n1, mp = pat
    nb = {a: set() for a in A}; a = 0
    for _ in range(n5): nb[a] = set(range(3)); a += 1
    for i, (mi, pi) in enumerate(mp):
        for _ in range(mi): nb[a] = set(range(5)) - {i}; a += 1
    for i, (mi, pi) in enumerate(mp):
        for _ in range(pi): nb[a] = {i}; a += 1
    k = {v: len(nb[v]) for v in A}
    lo = {3: 3, 0: 6}; hi = {3: 4, 0: 7}
    vid = itertools.count(1); e = {}
    for u, v in itertools.combinations(A, 2): e[(u, v)] = next(vid)
    top = [45]; cnf = []
    def card(lits, bound, kind):
        f = CardEnc.atmost if kind == 'le' else CardEnc.atleast
        c = f(lits=lits, bound=bound, top_id=top[0], encoding=EncType.seqcounter)
        top[0] = max(top[0], c.nv); cnf.extend(c.clauses)
    for v in A:
        d = [e[(min(v, w), max(v, w))] for w in A if w != v]
        card(d, hi[k[v]], 'le'); card(d, lo[k[v]], 'ge')
    # the q's common neighbours: no K7 through Q is handled lazily; fixed part: vertices seeing all five q's are independent
    for u, v in itertools.combinations(A, 2):
        pass
    for (i, j) in pairs:
        verts = A + [n + i, n + j]; x = {}
        for v in verts:
            for c in range(6):
                top[0] += 1; x[(v, c)] = top[0]
            cnf.append([x[(v, c)] for c in range(6)])
        cnf.append([x[(n + i, 0)]]); cnf.append([x[(n + j, 1)]])
        for v in A:
            if i in nb[v]: cnf.append([-x[(v, 0)]])
            if j in nb[v]: cnf.append([-x[(v, 1)]])
        for (u, v), ev in e.items():
            for c in range(6): cnf.append([-ev, -x[(u, c)], -x[(v, c)]])
    S = Cadical153(bootstrap_with=cnf)
    t0 = time.time(); it = 0
    while True:
        if time.time() - t0 > tlimit: return 'TIME', it, None
        if not S.solve(): return 'UNSAT', it, None
        it += 1; m = S.get_model()
        adj = {v: set() for v in A + Q}
        for (u, v), ev in e.items():
            if m[ev - 1] > 0: adj[u].add(v); adj[v].add(u)
        for v in A:
            for i in nb[v]: adj[v].add(n + i); adj[n + i].add(v)
        for i, j in pairs: adj[n + i].add(n + j); adj[n + j].add(n + i)
        bad = False
        G = nx.Graph(); G.add_nodes_from(adj); G.add_edges_from((u, v) for u in adj for v in adj[u] if u < v)
        for cq in nx.find_cliques(G):
            if len(cq) >= 7:
                for sub in itertools.combinations(sorted(cq), 7):
                    S.add_clause([-e[(u, v)] for u, v in itertools.combinations([w for w in sub if w < n], 2)])
                bad = True
        for T in triples:
            verts = A + [n + i for i in T]; idx = {v: q for q, v in enumerate(verts)}
            X = lambda v, c: idx[v] * 6 + c + 1
            cl = [[X(v, c) for c in range(6)] for v in verts]
            for u, v in itertools.combinations(verts, 2):
                if v in adj[u]:
                    for c in range(6): cl.append([-X(u, c), -X(v, c)])
            with Glucose4(bootstrap_with=cl) as s2:
                if s2.solve():
                    mm = set(l for l in s2.get_model() if l > 0)
                    col = {v: next(c for c in range(6) if X(v, c) in mm) for v in verts}
                    S.add_clause([e[(u, v)] for u, v in itertools.combinations(A, 2) if col[u] == col[v] and v not in adj[u]])
                    bad = True
        if not bad:
            return 'SAT', it, sorted((u, v) for u in adj for v in adj[u] if u < v)


if __name__ == "__main__":
    r, it, edges = run((5, 0, 0, ((0, 0),) * 5), 300)
    print("control (three clique vertices, five common outside neighbours):", r, "after", it, "candidates")
    if edges:
        G = nx.Graph(edges); deg = sorted(d for _, d in G.degree())
        B = nx.Graph(); parts = [[0,1,2],[3,4],[5,6,7],[8,9],[10,11,12]]
        for i, P in enumerate(parts):
            B.add_edges_from(itertools.combinations(P, 2)); B.add_edges_from((u, v) for u in P for v in parts[(i+1) % 5])
        print("  vertices", G.number_of_nodes(), "edges", G.number_of_edges(), "degrees", deg)
        print("  largest clique", max(len(c) for c in nx.find_cliques(G)), "; isomorphic to the C5 blow-up 3,2,3,2,3:", nx.is_isomorphic(G, B))
