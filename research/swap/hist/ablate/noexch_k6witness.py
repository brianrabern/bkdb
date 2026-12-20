import sys, os, runpy, json, collections, atexit
H = '..'
sys.path.insert(0, H); os.chdir(H)
import hist, networkx as nx
hist.Hist.view_violations = lambda self, *a, **k: []
hist.Hist.sigma_violations = lambda self, *a, **k: []
hist.Hist.vm_violations = lambda self, *a, **k: []
LAST = [None]; T = collections.defaultdict(collections.Counter); CASE = [0]
_init = hist.Hist.__init__
def init(self, *a, **k):
    _init(self, *a, **k); LAST[0] = self; CASE[0] += 1
hist.Hist.__init__ = init
_fc = nx.find_cliques
def fc(G, *a, **k):
    out = list(_fc(G, *a, **k))
    for c in out:
        if len(c) >= 6: T[CASE[0]][' '.join(sorted(LAST[0].nm(i) for i in c))] += 1
    return iter(out)
hist.nx.find_cliques = fc
tag = os.environ.get('TAG', 'x')
atexit.register(lambda: json.dump({str(k): v.most_common() for k, v in T.items()}, open(f'out/k6w_{tag}.json', 'w')))
sys.argv = ['k2x.py'] + sys.argv[1:]
runpy.run_path(os.path.join(H, 'k2x.py'), run_name='__main__')
