# Exhaustive search for a counterexample to the named-colours statement with exactly n vertices
# (docs/TOWARD_BK9.md, sections 29 and 30).
#
# An instance is a graph G on n vertices with maximum degree <= 9 and no K9, and a partial map c from
# vertices of degree <= 8 to colours 0..7 that is a proper partial colouring ("indep") or whose classes
# induce a matching ("matching"). A counterexample is an instance with no proper 8-colouring phi such that
# phi(v) != c(v) wherever c is defined.
#
# A counterexample with the fewest vertices has d(v) + [c(v) defined] >= 8 at every vertex (otherwise
# delete v, solve the rest, and colour v last). The search is restricted to such instances, so
# "no instance found for n = 8, ..., N" means: no counterexample with at most N vertices.
#
# Method: one SAT solver holds the unknown instance (edge variables and forbidden-colour variables);
# a second finds a colouring for each proposed instance; each colouring found becomes the clause
# "some pair with equal colours is an edge, or some vertex is forbidden its colour".
#
# usage: python3 nc_small.py N MODE SECONDS OUT.json
# needs: python-sat
import itertools, json, sys, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType


def search(n, mode, tlimit):
    t0 = time.time()
    V = range(n)
    nv = [0]

    def new():
        nv[0] += 1
        return nv[0]

    e = {}
    for u in V:
        for v in V:
            if u < v: e[u, v] = e[v, u] = new()
    x = {(v, k): new() for v in V for k in range(8)}
    f = {v: new() for v in V}
    outer = Cadical153()
    for v in V:
        for k in range(8):
            outer.add_clause([-x[v, k], f[v]])
            for l in range(k + 1, 8): outer.add_clause([-x[v, k], -x[v, l]])
        outer.add_clause([-f[v]] + [x[v, k] for k in range(8)])
        lits = [e[v, u] for u in V if u != v] + [f[v]]
        for enc in (CardEnc.atmost(lits=lits, bound=9, top_id=nv[0], encoding=EncType.seqcounter),):
            nv[0] = max(nv[0], enc.nv)
            for cl in enc.clauses: outer.add_clause(cl)
        enc = CardEnc.atleast(lits=lits, bound=8, top_id=nv[0], encoding=EncType.seqcounter)
        nv[0] = max(nv[0], enc.nv)
        for cl in enc.clauses: outer.add_clause(cl)
    for u in V:
        for v in V:
            if u < v:
                if mode == 'indep':
                    for k in range(8): outer.add_clause([-x[u, k], -x[v, k], -e[u, v]])
    if mode == 'matching':
        for v in V:
            for a, b in itertools.combinations([u for u in V if u != v], 2):
                for k in range(8):
                    outer.add_clause([-x[v, k], -x[a, k], -x[b, k], -e[v, a], -e[v, b]])
    for S in itertools.combinations(V, 9):
        outer.add_clause([-e[a, b] for a, b in itertools.combinations(S, 2)])
    # names in order of first use
    for v in V:
        for k in range(1, 8):
            outer.add_clause([-x[v, k]] + [x[u, k - 1] for u in range(v)])
    # inner solver: colourings, with selectors for edges and forbidden colours
    iv = [0]

    def inew():
        iv[0] += 1
        return iv[0]

    y = {(v, k): inew() for v in V for k in range(8)}
    E = {}
    for u in V:
        for v in V:
            if u < v: E[u, v] = inew()
    X = {(v, k): inew() for v in V for k in range(8)}
    inner = Cadical153()
    for v in V:
        inner.add_clause([y[v, k] for k in range(8)])
        for k in range(8):
            inner.add_clause([-X[v, k], -y[v, k]])
            for l in range(k + 1, 8): inner.add_clause([-y[v, k], -y[v, l]])
    for (u, v), s in E.items():
        for k in range(8): inner.add_clause([-s, -y[u, k], -y[v, k]])
    it = 0
    while True:
        if time.time() - t0 > tlimit:
            return dict(n=n, mode=mode, status='UNDECIDED (time)', iterations=it, seconds=round(time.time() - t0, 1))
        if not outer.solve():
            return dict(n=n, mode=mode, status='NO COUNTEREXAMPLE', iterations=it, seconds=round(time.time() - t0, 1))
        m = outer.get_model()
        val = lambda var: m[var - 1] > 0
        adj = {v: {u for u in V if u != v and val(e[u, v])} for v in V}
        c = {v: k for v in V for k in range(8) if val(x[v, k])}
        assum = [E[u, v] if v in adj[u] else -E[u, v] for (u, v) in E]
        assum += [X[v, k] if c.get(v) == k else -X[v, k] for v in V for k in range(8)]
        if not inner.solve(assumptions=assum):
            return dict(n=n, mode=mode, status='COUNTEREXAMPLE', iterations=it, seconds=round(time.time() - t0, 1),
                        edges=sorted((u, v) for u in V for v in adj[u] if u < v), c=c)
        mm = inner.get_model()
        phi = {v: next(k for k in range(8) if mm[y[v, k] - 1] > 0) for v in V}
        # spread the colouring out, so that the clause learnt is short
        changed = True
        while changed:
            changed = False
            size = [sum(1 for v in V if phi[v] == k) for k in range(8)]
            for v in V:
                for k in range(8):
                    if size[k] + 1 < size[phi[v]] and c.get(v) != k and all(phi[u] != k for u in adj[v]):
                        size[phi[v]] -= 1; size[k] += 1; phi[v] = k; changed = True
                        break
        outer.add_clause([e[u, v] for u in V for v in V if u < v and phi[u] == phi[v]] + [x[v, phi[v]] for v in V])
        it += 1


if __name__ == '__main__':
    r = search(int(sys.argv[1]), sys.argv[2], float(sys.argv[3]))
    json.dump(r, open(sys.argv[4], 'w'))
    print(r)
