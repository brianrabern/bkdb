import sys, os, runpy, json, collections, atexit
H = '..'
sys.path.insert(0, H); os.chdir(H)
import hist, networkx as nx
hist.Hist.view_violations = lambda self, *a, **k: []
hist.Hist.sigma_violations = lambda self, *a, **k: []
hist.Hist.vm_violations = lambda self, *a, **k: []
import twinall
T = collections.Counter(); K6 = [0]
_fa = twinall.cat.find_all
def fa(G, *a, **k):
    out = _fa(G, *a, **k)
    for S in out:
        g = nx.convert_node_labels_to_integers(G.subgraph(S)); T[nx.to_graph6_bytes(nx.from_graph6_bytes(nx.to_graph6_bytes(g, header=False).strip()), header=False).decode().strip() if False else twinall.cat.cert(g)] += 1
        REP.setdefault(twinall.cat.cert(g), nx.to_graph6_bytes(g, header=False).decode().strip())
    return out
REP = {}
twinall.cat.find_all = fa
tag = os.environ.get('TAG', 'x')
def dump():
    json.dump([[REP[c], n] for c, n in T.most_common()], open(f'out/tally_{tag}.json', 'w'))
atexit.register(dump)
sys.argv = ['k2x.py'] + sys.argv[1:]
runpy.run_path(os.path.join(H, 'k2x.py'), run_name='__main__')
