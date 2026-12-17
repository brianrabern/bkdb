"""print a twinall witness"""
import sys, json, networkx as nx
w = json.load(open(sys.argv[1])); L, M = w['L'], w['M']
G = nx.Graph(); G.add_nodes_from(range(M)); G.add_edges_from(w['edges'])
tw = {v: k for k, v in w['twins'].items()}
nm = lambda i: f'c{i}' if i < L else (f'x{tw[i]}' if i in tw else f'u{i}')
print('used', sum(w['used']), 'of', M, '| unnamed 3-part nbrs of cycle vertices:', [w['U'][c][:2] for c in range(L)])
for p in (0, 1):
    H = G.subgraph([i for i in range(L, M) if w['used'][i] and w['part'][i] == p])
    print(f'part {p}:')
    for comp in sorted(nx.connected_components(H), key=min):
        cs = sorted(comp)
        print('  ', [nm(i) for i in cs], 'K3' if len(cs) == 3 and H.subgraph(cs).number_of_edges() == 3 else f'e={H.subgraph(cs).number_of_edges()}',
              '| cycle nbrs:', {nm(i): [c for c in range(L) if G.has_edge(i, c)] for i in cs}, '| U:', {nm(i): w['U'][i] for i in cs})
for c in range(L):
    print(nm(c), 'P0:', [nm(k) for k in sorted(G[c]) if k >= L and w['part'][k] == 0], 'P1:', [nm(k) for k in sorted(G[c]) if k >= L and w['part'][k] == 1])
