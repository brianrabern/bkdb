# Simulate Cranston-Rabern move sequences (arXiv 1305.3526 Sec. 2) with parts allowed to have r=2.
# G critical with chi = Delta = 1 + sum(r). Find minimum (r)-partitions (sigma, then d_j(v)-r_j), then DFS over
# move sequences obeying: each vertex moves at most once; consecutive active components not joined.
# Report terminal states by type: 'unmoved' (active comp has an unmoved vertex but no legal move: blocked),
# 'exhausted' (every vertex of the active comp has moved).
import sys, itertools, random, networkx as nx
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

def min_partitions(G, r, tries=20, seed=0):
    n = G.number_of_nodes(); s = len(r); k = sum(r)
    cols = [i for i in range(s) for _ in range(r[i])]  # colour -> part
    found = []
    rnd = random.Random(seed)
    for v in G:
        # colour G - v with k colours, minimise edges inside parts (sigma) via cardinality bound search
        pool = IDPool(); x = lambda u, c: pool.id((u, c))
        S = Cadical153(); others = [u for u in G if u != v]
        for u in others:
            S.add_clause([x(u, c) for c in range(k)])
            for c1, c2 in itertools.combinations(range(k), 2): S.add_clause([-x(u, c1), -x(u, c2)])
        for a, b in G.edges():
            if v in (a, b): continue
            for c in range(k): S.add_clause([-x(a, c), -x(b, c)])
        # part indicator y(u,i) <-> OR_{c in part i} x(u,c); edge-in-part e(a,b)
        y = lambda u, i: pool.id(('y', u, i))
        for u in others:
            for i in range(s):
                cs = [c for c in range(k) if cols[c] == i]
                S.add_clause([-y(u, i)] + [x(u, c) for c in cs])
                for c in cs: S.add_clause([y(u, i), -x(u, c)])
        ein = []
        for a, b in G.edges():
            if v in (a, b): continue
            e = pool.id(('e', a, b)); ein.append(e)
            for i in range(s): S.add_clause([e, -y(a, i), -y(b, i)])
        best = None
        while S.solve():
            M = set(l for l in S.get_model() if l > 0)
            col = {u: next(c for c in range(k) if x(u, c) in M) for u in others}
            part = {u: cols[col[u]] for u in others}
            sig = sum(1 for a, b in G.edges() if v not in (a, b) and part[a] == part[b])
            best = (sig, part)
            if sig == 0: break
            for cl in CardEnc.atmost(ein, sig - 1, vpool=pool, encoding=EncType.seqcounter).clauses: S.add_clause(cl)
        S.delete()
        sig, part = best
        for j in range(s):
            P = dict(part); P[v] = j
            dj = sum(1 for u in G[v] if P[u] == j)
            found.append((sig, dj - r[j], P, j, v))
    m = min((f[0], f[1]) for f in found)
    return [f for f in found if (f[0], f[1]) == m]

def comp(G, P, j, v):
    H = G.subgraph([u for u in G if P[u] == j]); return set(nx.node_connected_component(H, v))

def joined(G, A, B):
    return all(G.has_edge(a, b) for a in A for b in B if a != b)

def dfs(G, r, P, j, v, moved, prevA, depth, stats, limit):
    if stats['nodes'] > limit: return
    stats['nodes'] += 1
    A = comp(G, P, j, v)
    moves = []
    for u in A:
        if u in moved: continue
        for i in range(len(r)):
            if i == j: continue
            if sum(1 for w in G[u] if P[w] == i) != r[i]: continue
            P2 = dict(P); P2[u] = i
            A2 = comp(G, P2, i, u)
            if joined(G, A - {u}, A2 - {u}): stats['joinblock'] += 1; continue
            moves.append((u, i, P2))
    if not moves:
        kind = 'exhausted' if A <= moved else 'unmoved'
        stats[kind] += 1
        if kind == 'exhausted' and stats['ex_example'] is None:
            stats['ex_example'] = (sorted(A), j, depth)
        return
    for u, i, P2 in moves:
        dfs(G, r, P2, i, u, moved | {u}, A, depth + 1, stats, limit)

def run(name, G, r, limit=200000):
    D = max(d for _, d in G.degree())
    assert 1 + sum(r) == D, (name, r, D)
    mins = min_partitions(G, r)
    stats = dict(nodes=0, exhausted=0, unmoved=0, joinblock=0, ex_example=None)
    for sig, extra, P, j, v in mins[:6]:
        dfs(G, r, P, j, v, frozenset(), None, 0, stats, limit)
    print(name, 'r=', r, 'min partitions', len(mins), stats, flush=True)

if __name__ == '__main__':
    C5K3 = nx.Graph()
    for i in range(5):
        for a in range(3):
            for b in range(3):
                if (i, a) < (i, b): C5K3.add_edge((i, a), (i, b))
                C5K3.add_edge((i, a), ((i + 1) % 5, b))
    C5K3 = nx.convert_node_labels_to_integers(C5K3)
    M72 = C5K3.copy(); M72.remove_nodes_from([0, 6])  # remove two non-adjacent vertices (blobs 0 and 2)
    M72 = nx.convert_node_labels_to_integers(M72)
    M71 = nx.complete_graph(5);
    for e in range(3): M71.add_node(5 + e)
    M71.add_edges_from((a, 5 + e) for a in range(5) for e in range(3))
    M71.add_edges_from((8 + a, 8 + b) for a in range(6) for b in range(6) if a < b)
    M71.add_edges_from([(5, 8), (5, 9), (6, 10), (6, 11), (7, 12), (7, 13)])
    for nm, g in (('C5[K3]', C5K3), ('M72', M72), ('M71', M71)):
        print(nm, g.number_of_nodes(), 'Delta', max(d for _, d in g.degree()), 'omega', max(len(c) for c in nx.find_cliques(g)))
    run('C5[K3]', C5K3, [3, 2, 2]); run('C5[K3]', C5K3, [4, 3])
    run('M72', M72, [2, 2, 2]); run('M72', M72, [3, 3])
    run('M71', M71, [2, 2, 2]); run('M71', M71, [3, 3])
