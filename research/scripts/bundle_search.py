
import sys, itertools, time, json
from pysat.solvers import Cadical153, Glucose4
from pysat.card import CardEnc, EncType
import networkx as nx

def search(n, k7free=True, tlimit=600, log=None, seedfix=True, exact=False):
    """Clique bundle on A0 = 0..n-1, Q = n..n+4 (a K5).  Returns ('SAT', edges) / ('UNSAT', None) / ('TIME', None)."""
    t0 = time.time()
    A = list(range(n)); Q = list(range(n, n + 5))
    vid = itertools.count(1)
    e = {}
    for u, v in itertools.combinations(A, 2): e[(u, v)] = next(vid)
    g = {}
    for i in range(5):
        for a in A: g[(i, a)] = next(vid)
    top = [max(g.values())]
    cnf = []
    def E(u, v):
        if u > v: u, v = v, u
        if v < n: return e[(u, v)]
        if u < n: return g[(v - n, u)]
        return None  # both in Q: always adjacent
    def card(lits, bound, kind, guard=None):
        if kind == 'eq': c = CardEnc.equals(lits=lits, bound=bound, top_id=top[0], encoding=EncType.seqcounter)
        elif kind == 'le': c = CardEnc.atmost(lits=lits, bound=bound, top_id=top[0], encoding=EncType.seqcounter)
        else: c = CardEnc.atleast(lits=lits, bound=bound, top_id=top[0], encoding=EncType.seqcounter)
        top[0] = max(top[0], c.nv)
        for cl in c.clauses: cnf.append(cl + ([-guard] if guard else []))
    # each q has exactly five neighbours in A0; N(q0) = {0..4} without loss of generality
    # each q has four or five neighbours in A0 (after junk vertices are removed); N(q0) is {0..3} or {0..4}
    for i in range(5):
        card([g[(i, a)] for a in A], 5, 'le'); card([g[(i, a)] for a in A], 4, 'ge')
    if seedfix:
        for a in A:
            if a < 4: cnf.append([g[(0, a)]])
            elif a > 4: cnf.append([-g[(0, a)]])
    triples = list(itertools.combinations(range(5), 3))
    for a in A:
        dA = [E(a, b) for b in A if b != a]
        card(dA + [g[(i, a)] for i in range(5)], 9, 'le')           # degree at most nine
        sel = []
        for T in triples:
            lits = dA + [g[(i, a)] for i in T]
            card(lits, 7, 'le')                                        # degree in A0 + T at most seven
            if exact: card(lits, 6, 'ge')
            else:
                top[0] += 1; s = top[0]; sel.append(s)
                card(lits, 6, 'ge', guard=s)
        if not exact: cnf.append(sel)
    # A0 + any pair is 6-colourable
    pairs = list(itertools.combinations(range(5), 2))
    for (i, j) in pairs:
        verts = A + [n + i, n + j]
        x = {}
        for v in verts:
            for c in range(6):
                top[0] += 1; x[(v, c)] = top[0]
            cnf.append([x[(v, c)] for c in range(6)])
        cnf.append([x[(n + i, 0)]]); cnf.append([x[(n + j, 1)]])
        for u, v in itertools.combinations(verts, 2):
            ev = E(u, v)
            for c in range(6):
                if ev is None: cnf.append([-x[(u, c)], -x[(v, c)]])
                else: cnf.append([-ev, -x[(u, c)], -x[(v, c)]])
    S = Cadical153(bootstrap_with=cnf)
    def colour(adj, verts):
        """6-colouring of the graph on verts, or None."""
        idx = {v: k for k, v in enumerate(verts)}
        cl = []
        X = lambda v, c: idx[v] * 6 + c + 1
        for v in verts: cl.append([X(v, c) for c in range(6)])
        for u, v in itertools.combinations(verts, 2):
            if v in adj[u]:
                for c in range(6): cl.append([-X(u, c), -X(v, c)])
        with Glucose4(bootstrap_with=cl) as s2:
            if not s2.solve(): return None
            m = set(l for l in s2.get_model() if l > 0)
        col = {}
        for v in verts:
            for c in range(6):
                if X(v, c) in m: col[v] = c; break
        # balance: move vertices from large classes to smaller ones when proper
        changed = True
        while changed:
            changed = False
            size = [sum(1 for v in verts if col[v] == c) for c in range(6)]
            for v in verts:
                for c in range(6):
                    if size[c] + 1 < size[col[v]] and all(col[w] != c for w in adj[v] if w in idx):
                        size[col[v]] -= 1; size[c] += 1; col[v] = c; changed = True; break
        return col
    it = 0; nk7 = 0; ncol = 0
    while True:
        if time.time() - t0 > tlimit: return 'TIME', None, it
        if not S.solve(): return 'UNSAT', None, it
        it += 1
        m = S.get_model(); val = lambda x: m[x - 1] > 0
        adj = {v: set() for v in A + Q}
        for (u, v), x in e.items():
            if val(x): adj[u].add(v); adj[v].add(u)
        for (i, a), x in g.items():
            if val(x): adj[n + i].add(a); adj[a].add(n + i)
        for i, j in itertools.combinations(range(5), 2): adj[n + i].add(n + j); adj[n + j].add(n + i)
        bad = False
        if k7free:
            G = nx.Graph(); G.add_nodes_from(adj)
            for u in adj:
                for v in adj[u]:
                    if u < v: G.add_edge(u, v)
            for cq in nx.find_cliques(G):
                if len(cq) >= 7:
                    for sub in itertools.combinations(sorted(cq), 7):
                        S.add_clause([-E(u, v) for u, v in itertools.combinations(sub, 2) if E(u, v) is not None])
                        nk7 += 1
                    bad = True
        for T in triples:
            verts = A + [n + i for i in T]
            col = colour(adj, verts)
            if col is not None:
                cl = [E(u, v) for u, v in itertools.combinations(verts, 2) if col[u] == col[v] and E(u, v) is not None]
                S.add_clause(cl); ncol += 1; bad = True
        if log and it % 200 == 0:
            print(f"  n={n} it={it} k7-clauses={nk7} colour-clauses={ncol} t={time.time()-t0:.0f}s", file=log, flush=True)
        if not bad:
            edges = sorted((u, v) for u in adj for v in adj[u] if u < v)
            return 'SAT', edges, it

if __name__ == "__main__":
    mode = sys.argv[1]
    out = open(sys.argv[2], "a")
    if mode == "sanity":
        for n in (5, 6, 7):
            r, edges, it = search(n, k7free=False, tlimit=120, log=out)
            print(f"sanity (K7 allowed) n={n}: {r} after {it} candidates" + (f"; edges={edges}" if edges else ""), file=out, flush=True)
    else:
        for n in range(int(sys.argv[3]), int(sys.argv[4]) + 1):
            ex = len(sys.argv) > 6 and sys.argv[6] == "exact"
            r, edges, it = search(n, k7free=True, tlimit=float(sys.argv[5]), log=out, exact=ex)
            print(f"RESULT K7-free n={n} exact={ex}: {r} after {it} candidates", file=out, flush=True)
            if edges:
                print("EDGES " + json.dumps(edges), file=out, flush=True); break
