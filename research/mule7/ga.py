# Independent re-implementation (fresh code, works in G directly, Glucose4).
# Searches graphs G on N vertices with: all degrees in [6,7], alpha(G)=A exactly,
# omega(G)<=6, no triangle with >=5 common neighbours (no K3vE5), chi(G)>=7.
# FOUND = counterexample to "D7 for alpha=A" (and a candidate 7-mule other than M71/M72).
# Usage: python3 ga.py A N  [env SHARD=i/m LOG=file TLIM=sec SOLVER=g4|cd]
import sys, os, itertools, time, ast
import networkx as nx
from pysat.solvers import Glucose4, Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

A = int(sys.argv[1]); N = int(sys.argv[2])
DLO, DHI, OM, KC = 6, 7, 7, 6
TRI = int(os.environ.get('TRI', '5'))
TLIM = float(os.environ.get('TLIM', '0'))
SOLV = Glucose4 if os.environ.get('SOLVER', 'g4') == 'g4' else Cadical153
SUBS = [frozenset(c) for r in range(1, A + 1) for c in itertools.combinations(range(A), r)]

def patterns():
    """All multisets of nonempty attachment sets (one per outside vertex) with S-degrees in [DLO,DHI],
    and |A_v| <= DHI (trivially true), canonical under Sym(A)."""
    m = N - A; out = set()
    perms = list(itertools.permutations(range(A)))
    def rec(i, left, cnt, deg):
        if i == len(SUBS):
            if left == 0 and all(DLO <= d <= DHI for d in deg):
                key = min(tuple(sorted((tuple(sorted(p[x] for x in s)), c) for s, c in cnt)) for p in perms)
                out.add(key)
            return
        s = SUBS[i]
        for c in range(left + 1):
            nd = list(deg)
            ok = True
            for x in s:
                nd[x] += c
                if nd[x] > DHI: ok = False
            if not ok: break
            rec(i + 1, left - c, cnt + ([(s, c)] if c else []), nd)
    rec(0, m, [], [0] * A)
    return sorted(out)

def sixcol(G):
    S = Glucose4(); x = lambda v, c: v * KC + c + 1
    for v in G: S.add_clause([x(v, c) for c in range(KC)])
    for u, v in G.edges():
        for c in range(KC): S.add_clause([-x(u, c), -x(v, c)])
    S.add_clause([x(0, 0)])
    r = S.solve(); M = set(l for l in S.get_model() if l > 0) if r else None; S.delete()
    return {v: next(c for c in range(KC) if x(v, c) in M) for v in G} if r else None

def run(pat):
    att = {}  # vertex -> attachment set
    v = A
    for s, c in pat:
        for _ in range(c): att[v] = frozenset(s); v += 1
    assert v == N
    pool = IDPool(); S = SOLV()
    fixed = {}; var = {}
    def e(u, w):
        if u > w: u, w = w, u
        if u < A and w < A: return False
        if u < A: return u in att[w]
        return var[(u, w)]
    for u, w in itertools.combinations(range(A, N), 2): var[(u, w)] = pool.id((u, w))
    for u in range(A, N):
        L = [var[tuple(sorted((u, w)))] for w in range(A, N) if w != u]
        lo, hi = DLO - len(att[u]), DHI - len(att[u])
        if lo > 0:
            for cl in CardEnc.atleast(L, lo, vpool=pool, encoding=EncType.totalizer).clauses: S.add_clause(cl)
        for cl in CardEnc.atmost(L, hi, vpool=pool, encoding=EncType.totalizer).clauses: S.add_clause(cl)
    # symmetry: consecutive vertices with equal attachment -> lex order of rows (Codish et al.)
    for i in range(A, N - 1):
        j = i + 1
        if att[i] != att[j]: continue
        cols = [c for c in range(A, N) if c not in (i, j)]
        a = [var[tuple(sorted((i, c)))] for c in cols]; b = [var[tuple(sorted((j, c)))] for c in cols]
        # a >=lex b  (row i lexicographically >= row j), encoded with equality prefix vars
        prev = None
        for k, (p, q) in enumerate(zip(a, b)):
            pre = [-prev] if prev is not None else []
            S.add_clause(pre + [p, -q])            # if prefix equal then p>=q
            eq = pool.id(('eq', i, k))
            # eq_k <-> prefix_equal and p==q
            if prev is not None: S.add_clause([-eq, prev])
            S.add_clause([-eq, -p, q]); S.add_clause([-eq, p, -q])
            S.add_clause(pre + [p, q, eq]); S.add_clause(pre + [-p, -q, eq])
            prev = eq
    it = 0; t0 = time.time()
    while S.solve():
        it += 1
        M = set(l for l in S.get_model() if l > 0)
        G = nx.Graph(); G.add_nodes_from(range(N))
        G.add_edges_from((u, w) for u, w in itertools.combinations(range(N), 2)
                         if (lambda t: t if isinstance(t, bool) else t in M)(e(u, w)))
        lit = lambda u, w: e(u, w)
        def notedge_clause(pairs):  # clause: at least one of these pairs is an edge
            return [lit(u, w) for u, w in pairs if not isinstance(lit(u, w), bool)]
        def edge_clause(pairs):     # clause: at least one of these pairs is a non-edge
            return [-lit(u, w) for u, w in pairs if not isinstance(lit(u, w), bool)]
        H = nx.complement(G)
        I = max(nx.find_cliques(H), key=len)
        if len(I) > A:
            S.add_clause(notedge_clause(itertools.combinations(I[:A + 1], 2))); continue
        K = max(nx.find_cliques(G), key=len)
        if len(K) >= OM:
            S.add_clause(edge_clause(itertools.combinations(K[:OM], 2))); continue
        cut = None
        for t in itertools.combinations(range(N), 3):
            a_, b_, c_ = t
            if G.has_edge(a_, b_) and G.has_edge(a_, c_) and G.has_edge(b_, c_):
                cn = set(G[a_]) & set(G[b_]) & set(G[c_])
                if len(cn) >= TRI:
                    cn = sorted(cn)[:TRI]
                    cut = edge_clause(list(itertools.combinations(t, 2)) + [(x, z) for x in t for z in cn]); break
        if cut is not None: S.add_clause(cut); continue
        col = sixcol(G)
        if col is None:
            return ('FOUND', it, nx.to_graph6_bytes(G, header=False).decode().strip())
        S.add_clause(notedge_clause([(u, w) for u, w in itertools.combinations(range(N), 2) if col[u] == col[w]]))
        if TLIM and time.time() - t0 > TLIM: return ('TIMEOUT', it, '%.0fs' % (time.time() - t0))
    return ('UNSAT', it, '%.0fs' % (time.time() - t0))

if __name__ == '__main__':
    P = patterns(); print('patterns', len(P), flush=True)
    if os.environ.get('COUNT'): sys.exit()
    sh = os.environ.get('SHARD')
    if sh:
        i, m = map(int, sh.split('/')); P = [p for k, p in enumerate(P) if k % m == i]
    LOG = os.environ.get('LOG'); done = set()
    if LOG and os.path.exists(LOG):
        for l in open(LOG):
            if l.startswith('P '): done.add(l.split(' | ')[0][2:])
    for p in P:
        if repr(p) in done: continue
        r = run(p); line = 'P %r | %s' % (p, r); print(line, flush=True)
        if LOG and r[0] != 'TIMEOUT': open(LOG, 'a').write(line + '\n')
    print('DONE', flush=True)
