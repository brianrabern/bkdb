"""Print a static.py witness and run the lazy checks (K6, induced K3 v P4). usage: python3 show.py wit.json"""
import json, sys, itertools, networkx as nx
w = json.load(open(sys.argv[1])); M = len(w['part']); G = nx.Graph(); G.add_nodes_from(range(M)); G.add_edges_from(w['edges'])
part = w['part']; U = w['U']
used = [i for i in range(M) if G.degree(i) > 0]
print('named vertices with a named neighbour:', len(used), 'of', M)
for i in used:
    nb = {p: sorted(k for k in G[i] if part[k] == p) for p in range(3)}
    print(f'{i:3d} P{part[i]+1} deg {G.degree(i)+sum(U[i])}  ' + '  '.join(f'P{p+1}:{nb[p]}+{U[i][p]}' for p in range(3)))
H = G.subgraph(used)
k6 = [c for c in nx.find_cliques(H) if len(c) >= 6]; print('cliques >= 6:', k6[:3])
print('max clique', max(len(c) for c in nx.find_cliques(H)))
K3P4 = nx.join(nx.complete_graph(3), nx.path_graph(4)) if hasattr(nx, 'join') else None
if K3P4 is None:
    K3P4 = nx.Graph(); K3P4.add_edges_from([(0,1),(0,2),(1,2),(3,4),(4,5),(5,6)] + [(a,b) for a in range(3) for b in range(3,7)])
gm = nx.algorithms.isomorphism.GraphMatcher(H, K3P4)
print('induced K3 v P4:', next(iter(gm.subgraph_isomorphisms_iter()), None))
