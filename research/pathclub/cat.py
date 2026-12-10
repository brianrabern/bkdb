# d1-reducible catalogue matcher (pynauty certificates instead of labelg).
import networkx as nx, pynauty, itertools, os, pickle
D = os.path.dirname(os.path.abspath(__file__))
SRC = os.environ.get('BK_CATALOGUE', os.path.join(D, 'catalogue'))  # dir with the two .g6 catalogues

def cert(G):
    n = G.number_of_nodes(); idx = {v: i for i, v in enumerate(G.nodes())}
    adj = {i: [] for i in range(n)}
    for a, b in G.edges(): adj[idx[a]].append(idx[b])
    return (n, pynauty.certificate(pynauty.Graph(n, adjacency_dict=adj)))

def load():
    pk = os.path.join(D, 'cat.pkl')
    if os.path.exists(pk): return pickle.load(open(pk, 'rb'))
    C = set(); minE = {}
    for f in ('d1AT_minimal_6to9.g6', 'alpha2_configs.g6'):
        for l in open(os.path.join(SRC, f)):
            l = l.strip()
            if not l: continue
            g = nx.from_graph6_bytes(l.encode()); C.add(cert(g))
            n = g.number_of_nodes(); minE[n] = min(minE.get(n, 99), g.number_of_edges())
    pickle.dump((C, minE), open(pk, 'wb')); return C, minE

CAT, MINE = load()

def find(G, kmin=6, kmax=9, limit=1):
    res = find_all(G, kmin, kmax, limit)
    return res[0] if res else None

def find_all(G, kmin=6, kmax=9, limit=30):
    """Return a vertex set inducing a catalogue graph, or None. Only subsets with min degree >=3."""
    H = nx.k_core(G, 3)
    nodes = sorted(H.nodes()); pos = {v: i for i, v in enumerate(nodes)}
    nb = {v: set(H[v]) for v in nodes}
    # ESU enumeration of connected induced subgraphs
    def ext(sub, extn, v0):
        k = len(sub)
        if kmin <= k:
            S = H.subgraph(sub)
            if S.number_of_edges() >= MINE.get(k, 0) and min(d for _, d in S.degree()) >= 3:
                if cert(S) in CAT:
                    out.append(list(sub)); return len(out) >= limit
        if k == kmax: return False
        extn = list(extn)
        while extn:
            w = extn.pop()
            nsub = sub | {w}
            excl = set().union(*(nb[u] for u in sub)) | sub
            nx_ = set(extn) | {u for u in nb[w] if pos[u] > pos[v0] and u not in excl}
            if ext(nsub, nx_, v0): return True
        return False
    out = []
    for v in nodes:
        if ext({v}, {u for u in nb[v] if pos[u] > pos[v]}, v): break
    return out

if __name__ == '__main__':
    print(len(CAT), MINE)
    # self-test: K3 v P4 (=P7^4) must be found; C5[K3] contains it? test a few
    g = nx.complete_graph(3); g = nx.disjoint_union(g, nx.path_graph(4))
    g.add_edges_from((a, b) for a in range(3) for b in range(3, 7))
    print('K3vP4 found:', find(g))
    print('K6 minus nothing (not in cat expected?):', find(nx.complete_graph(6)))
    print('C5[K3] found:', find(nx.lexicographic_product(nx.cycle_graph(5), nx.complete_graph(3))))
