import sys, os, itertools, collections, networkx as nx
sys.path.insert(0, '../../../swap/twinall'); sys.path.insert(0, '../../../pathclub')
os.chdir('../../../swap/twinall')
import twinall; twinall.load_cat(); cat = twinall.cat
from networkx.generators.atlas import graph_atlas_g
from networkx.algorithms import isomorphism as iso
A = graph_atlas_g()
def omega(H): return max((len(c) for c in nx.find_cliques(H)), default=0)
def join(t, H):
    J = nx.Graph(); n = H.number_of_nodes(); J.add_nodes_from(range(n + t)); J.add_edges_from(H.edges())
    K = list(range(n, n + t)); J.add_edges_from(itertools.combinations(K, 2)); J.add_edges_from((k, v) for k in K for v in range(n)); return J
def contains(H, F):   # F as a (not necessarily induced) spanning-or-smaller subgraph of H
    return iso.GraphMatcher(H, F).subgraph_is_monomorphic()
def name(H):
    return 'e=%d deg=%s comps=%s compl-edges=%s' % (H.number_of_edges(), sorted(dict(H.degree()).values()), sorted(len(c) for c in nx.connected_components(H)), sorted(nx.complement(H).edges()))
S = {}
for t, wmax, n in ((2, 3, 5), (2, 3, 6), (2, 3, 7), (3, 2, 5), (4, 1, 3), (4, 1, 4), (4, 1, 5), (1, 4, 6)):
    surv = []
    for H in A:
        if H.number_of_nodes() != n: continue
        H = nx.convert_node_labels_to_integers(H)
        if omega(H) > wmax: continue
        if not cat.find_all(join(t, H), 6, 9, 1): surv.append(H)
    S[t, n] = surv
    print(f'K{t} v H, |H|={n}: survivors {len(surv)}')
    if t == 2 and n in (5, 6) or t == 4:
        for H in surv: print('   ', name(H))
F = nx.Graph(); F.add_edges_from([(0, 1), (2, 3), (2, 4), (3, 4)]); F.add_node(5)          # K2 + K3 + K1
print('K2 v H survivors (|H|=6) containing K3+K2+K1:', sum(contains(H, F) for H in S[2, 6]))
F2 = nx.Graph(); F2.add_edges_from([(0, 1), (2, 3)]); F2.add_nodes_from([4, 5])            # 2K2 + 2K1
print('K2 v H survivors (|H|=6) containing 2K2+2K1:', sum(contains(H, F2) for H in S[2, 6]))
F3 = nx.Graph(); F3.add_edges_from([(0, 1), (2, 3)]); F3.add_nodes_from([4])               # 2K2 + K1  (a,b | g1,g2 | e3)
print('K2 v H survivors (|H|=5) containing 2K2+K1:', sum(contains(H, F3) for H in S[2, 5]), [name(H) for H in S[2, 5] if contains(H, F3)])
import pickle; pickle.dump({k: [sorted(H.edges()) for H in v] for k, v in S.items()}, open('out/joins_survivors.pkl', 'wb'))
