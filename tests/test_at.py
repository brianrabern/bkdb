import networkx as nx, itertools
from bkdb import at
def test_known():
    K = lambda s: list(itertools.combinations(s, 2))
    # two K5 sharing 4 vertices (E2 v K4) is NOT d1-AT; K4 v E2... checked earlier in project
    G = nx.Graph(K(range(5)) + K([1, 2, 3, 4, 5]))
    assert at.find_witness(G, at.caps_for(G)) is None
    # Landon's first AT graph must verify
    s = '0001011001011001110111011110'; n = 8; G = nx.Graph(); G.add_nodes_from(range(n)); k = 0
    for i in range(n):
        for j in range(i + 1, n):
            if s[k] == '1': G.add_edge(i, j)
            k += 1
    caps = at.caps_for(G); t = at.find_witness(G, caps); assert t is not None
    ok, why = at.check_witness(G, caps, t); assert ok, why
    bad = dict(t); v = next(iter(bad)); bad[v] += 1
    assert not at.check_witness(G, caps, bad)[0]
if __name__ == '__main__': test_known(); print('ok')
