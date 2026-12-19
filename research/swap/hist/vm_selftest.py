"""Self-test of the virtual 3-part moves of Hist.vm_violations (and Lemma 6(a) after such a move) on graphs that are
NOT 8-colourable in the (3,3,2) sense: G = complement of a sparse random graph on n vertices.  On every size-maximum,
sigma-minimum partition nothing may be reported, at any depth.  Counts the moves looked at.
Run: HIST_VM=2 python3 vm_selftest.py [seeds]"""
import sys, os, random, itertools, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import hist, xch
from hist_selftest import col3
cnt = collections.Counter(); _mv = hist.Hist.vm_moves; _six = hist.Hist.six_a
def mv(self, vw, w, adj):
    r = _mv(self, vw, w, adj); cnt['moves'] += len(r); return r
def six(self, *a):
    r = _six(self, *a); cnt['6a looked'] += 1; cnt['6a failed'] += bool(r); return r
hist.Hist.vm_moves = mv; hist.Hist.six_a = six
def run(n, m, seed, tot):
    rnd = random.Random(seed); prs = list(itertools.combinations(range(n), 2)); non = set(rnd.sample(prs, m))
    adj = {i: set() for i in range(n)}
    for i, j in prs:
        if (i, j) not in non: adj[i].add(j); adj[j].add(i)
    def adm(S): return xch.bipartite(set(S[2]), adj) and col3(S[0], adj) and col3(S[1], adj)
    for asg in itertools.product((0, 1, 2), repeat=n):
        S = [[u for u in range(n) if asg[u] == a] for a in range(3)]
        if len(S[2]) <= 4 and len(S[0]) <= 6 and len(S[1]) <= 6 and adm(S): tot['colourable'] += 1; return
    parts = []
    for v in range(n):
        others = [u for u in range(n) if u != v]
        for asg in itertools.product((0, 1, 2), repeat=n - 1):
            S = [[], [], []]
            for u, a in zip(others, asg): S[a].append(u)
            if not adm(S): continue
            sg = sum(1 for a_ in range(3) for x in S[a_] for y in S[a_] if x < y and y in adj[x])
            parts.append((len(S[2]), v, asg, sg))
    if not parts: tot['no partition'] += 1; return
    tot['graphs'] += 1; best = max(p[0] for p in parts); smin = min(p[3] for p in parts if p[0] == best)
    H = object.__new__(hist.Hist); H.nd = n; H.D = range(n); H.V = range(n)
    w = dict(used=[True] * n, B={}, U=collections.defaultdict(int)); rnd.shuffle(parts)
    for size, v, asg, sg in [p for p in parts if p[0] == best][:1500]:
        others = [u for u in range(n) if u != v]
        vw = dict(t=0, unc=v, part={u: a for u, a in zip(others, asg)}, st=dict(kind='K4'))
        sv = H.vm_violations(vw, w, adj, 2, 1); k = 'sigmin' if sg == smin else 'sigsub'
        tot[k][0] += 1; tot[k][1] += bool(sv)
        if k == 'sigmin' and sv:
            print('FALSE REPORT', n, m, seed, v, asg, {x: sv[0][x] for x in sv[0] if x != 'vw'}); sys.exit(1)
tot = collections.defaultdict(int); tot['sigmin'] = [0, 0]; tot['sigsub'] = [0, 0]
for seed in range(int(sys.argv[1]) if len(sys.argv) > 1 else 4):
    for n, m in ((10, 2), (10, 3), (11, 3), (11, 4), (11, 5)): run(n, m, seed, tot)
    print(seed, dict(tot), dict(cnt), flush=True)
