# Alon-Tarsi check that a join is d1-AT (hence d1-choosable): some orientation class with outdeg(v) <= d(v)-2
# for all v has (#even - #odd) != 0.  Brute force over all orientations.
import itertools, sys
from collections import defaultdict
def join(n1, e1, n2, e2):
    E = list(e1) + [(a+n1, b+n1) for a, b in e2] + [(i, j+n1) for i in range(n1) for j in range(n2)]
    return n1+n2, E
def d1AT(n, E):
    deg = [0]*n
    for a, b in E: deg[a] += 1; deg[b] += 1
    cnt = defaultdict(int)
    m = len(E)
    for mask in range(1 << m):
        out = [0]*n; ok = True
        for k, (a, b) in enumerate(E):
            if mask >> k & 1: out[b] += 1
            else: out[a] += 1
        if any(out[v] > deg[v]-2 for v in range(n)): continue
        cnt[tuple(out)] += -1 if bin(mask).count('1') & 1 else 1
    return any(c != 0 for c in cnt.values())
K = lambda t: [(i, j) for i in range(t) for j in range(i+1, t)]
P4 = [(0,1),(1,2),(2,3)]
print("K3 v P4 d1-AT:", d1AT(*join(3, K(3), 4, P4)))
print("K4 v E4 d1-AT:", d1AT(*join(4, K(4), 4, [])))
print("K4 v E3 d1-AT (expected False, exception):", d1AT(*join(4, K(4), 3, [])))
print("K3 v claw d1-AT (CR exception E3 v K1, |B|=4):", d1AT(*join(3, K(3), 4, [(0,1),(0,2),(0,3)])))
