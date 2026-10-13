# GR2 search over Z_r-symmetric graphs (vertex set [c] x Z_r, rotation i -> i+1).
# Find G with all degrees in {8,9}, omega<=5, NO induced bipartite B with G-B K4-free, and no AT-reducible
# induced subgraph found by the library search (closed nbhds + unions of touching K5s).  UNSAT => GR2 holds
# for all such symmetric graphs (modulo the region restriction of the killer, which only makes UNSAT harder).
import sys, itertools, time, collections, networkx as nx
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
c, r, TL = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
DEG = tuple(int(x) for x in (sys.argv[4] if len(sys.argv) > 4 else '89'))
V = [(s, i) for s in range(c) for i in range(r)]
P = IDPool(); S = Cadical153()
def okey(u, v):
    (s, i), (t, j) = u, v
    if (s, i) > (t, j): (s, i), (t, j) = (t, j), (s, i)
    d = (j - i) % r
    if s == t: d = min(d, r - d)
    return (s, t, d)
def E(u, v): return P.id(okey(u, v))
add = lambda cl: [S.add_clause(x) for x in cl]
import json, os
ST = f'gr2state_c{c}_r{r}_{"".join(map(str,DEG))}.jsonl'
INV = {}
def keyof(l):
    for k_, v_ in P.obj2id.items():
        pass
def save_clause(cl):
    rec = []
    for l in cl:
        o = P.id2obj[abs(l)]
        if not (isinstance(o, tuple) and len(o) == 3 and isinstance(o[0], int)): return   # only pure orbit-edge clauses are persisted
        rec.append([1 if l > 0 else -1, list(o)])
    _SF.write(json.dumps(rec) + '\n')
if os.path.exists(ST):
    nload = 0
    for line in open(ST):
        if line.strip():
            S.add_clause([sg * P.id(tuple(o)) for sg, o in json.loads(line)]); nload += 1
    print('resumed', nload, 'clauses', flush=True)
_SF = open(ST, 'a')
for s in range(c):
    u = (s, 0); lits = [E(u, w) for w in V if w != u]
    # same orbit var may repeat (d and -d within class): count multiplicity correctly via aux copies
    aux = []
    for w in V:
        if w == u: continue
        a = P.id(('deg', s, w)); S.add_clause([-a, E(u, w)]); S.add_clause([a, -E(u, w)]); aux.append(a)
    add(CardEnc.atmost(aux, max(DEG), vpool=P, encoding=EncType.seqcounter).clauses)
    add(CardEnc.atleast(aux, min(DEG), vpool=P, encoding=EncType.seqcounter).clauses)
    h9 = P.id(('NEED9', s))   # h9 -> this class has degree 9
    for cl in CardEnc.atleast(aux, 9, vpool=P, encoding=EncType.seqcounter).clauses: S.add_clause([-h9] + cl)
S.add_clause([P.id(('NEED9', s_)) for s_ in range(c)])   # Delta = 9 (else Brooks gives chi <= 8)
# library
IDX = collections.defaultdict(list)
_LIBF = os.environ.get('LIB', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data', 'library_d1.g6'))
for n_ in (0,):
    for l in open(_LIBF).read().split():
        H = nx.from_graph6_bytes(l.encode()); IDX[(H.number_of_nodes(), H.number_of_edges(), tuple(sorted(d for _, d in H.degree())))].append(H)
def find_red(G):
    regions = [sorted(set(G[v]) | {v}) for v in G if (v[1] == 0)]   # by symmetry only rotation reps
    K5 = [q for q in nx.find_cliques(G) if len(q) == 5]
    for A, B in itertools.combinations(K5, 2):
        U = set(A) | set(B)
        if len(U) <= 10 and any(x[1] == 0 for x in U) and (set(A) & set(B) or any(G.has_edge(a, b) for a in A for b in B)): regions.append(sorted(U))
    seen = set()
    for R in regions:
        for k in range(6, min(len(R), 9) + 1):
            for Sv in itertools.combinations(R, k):
                fs = frozenset(Sv)
                if fs in seen: continue
                seen.add(fs)
                H = G.subgraph(Sv)
                if H.number_of_edges() < 2 * k or min(d for _, d in H.degree()) < 3: continue
                key = (k, H.number_of_edges(), tuple(sorted(d for _, d in H.degree())))
                if key in IDX and any(nx.is_isomorphic(H, Q) for Q in IDX[key]): return Sv
    return None
def find_red_full(G):
    for k in range(6, 10):
        for Sv in itertools.combinations(sorted(G), k):
            H = G.subgraph(Sv); m = H.number_of_edges()
            if m < 2 * k: continue
            ds = tuple(sorted(d for _, d in H.degree()))
            if ds[0] < 3: continue
            key = (k, m, ds)
            if key in IDX and any(nx.is_isomorphic(H, Q) for Q in IDX[key]): return Sv
    return None
def r2set(G):
    Q = IDPool(); T = Cadical153(); a = lambda v: Q.id(('a', v)); b = lambda v: Q.id(('b', v))
    for v in G: T.add_clause([-a(v), -b(v)])
    for u, v in G.edges(): T.add_clause([-a(u), -a(v)]); T.add_clause([-b(u), -b(v)])
    for K in nx.enumerate_all_cliques(G):
        if len(K) == 4: T.add_clause([a(v) for v in K] + [b(v) for v in K])
        if len(K) > 4: break
    if not T.solve(): return None
    M = set(T.get_model()); return {v: (1 if a(v) in M else 2 if b(v) in M else 0) for v in G}
t0 = time.time(); it = nk = nr = 0
while time.time() - t0 < TL:
    it += 1
    if not S.solve():
        print(f'c={c} r={r} deg={DEG}: UNSAT after {it} iters ({nk} reducibility kills, {nr} R2 blocks) -> GR2 holds in this class ({time.time()-t0:.0f}s)', flush=True); break
    M = set(l for l in S.get_model() if l > 0)
    G = nx.Graph(); G.add_nodes_from(V)
    G.add_edges_from((u, v) for u, v in itertools.combinations(V, 2) if E(u, v) in M)
    big = [q for q in nx.find_cliques(G) if len(q) >= 6]
    if big:
        for q in big:
            cl = list({-E(u, v) for u, v in itertools.combinations(q[:6], 2)}); S.add_clause(cl); save_clause(cl)
        continue
    Sv = find_red(G)
    if Sv is not None:
        cl = list({(-E(u, v) if G.has_edge(u, v) else E(u, v)) for u, v in itertools.combinations(Sv, 2)}); S.add_clause(cl); save_clause(cl); nk += 1
        if nk % 200 == 0: _SF.flush()
        if nk % 50 == 0: print(f'  kills {nk} it {it} {time.time()-t0:.0f}s', flush=True)
        continue
    sig = r2set(G)
    if sig is None:
        Sv = find_red_full(G)
        if Sv is not None:
            cl = list({(-E(u, v) if G.has_edge(u, v) else E(u, v)) for u, v in itertools.combinations(Sv, 2)}); S.add_clause(cl); save_clause(cl); nk += 1
            print('  (full-search kill)', flush=True); continue
        print(f'c={c} r={r}: *** GR2 CANDIDATE COUNTEREXAMPLE (no R2-set, no local reducible config) after {it} iters:', flush=True)
        H = nx.convert_node_labels_to_integers(G, ordering='sorted'); print(nx.to_graph6_bytes(H, header=False).decode().strip(), flush=True); break
    nr += 1
    A = [v for v in V if sig[v] == 1]; B = [v for v in V if sig[v] == 2]; R = [v for v in V if sig[v] == 0]
    lits = {E(u, v) for X in (A, B) for u, v in itertools.combinations(X, 2)}
    lits = list(lits)
    for Qd in itertools.combinations(R, 4):
        z = P.id(('k4', it, Qd))
        for u, v in itertools.combinations(Qd, 2): S.add_clause([-z, E(u, v)])
        lits.append(z)
    S.add_clause(lits)
else:
    print(f'c={c} r={r}: budget, {it} iters, {nk} kills, {nr} R2 blocks', flush=True)
