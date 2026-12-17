"""Random check of the sigma arithmetic of Lemma S (exchange x <-> q with v active), no minimality involved.
before: v active, parts (Pa, Pb, P3) of V - v, x in Pb, q in P3.  after: same v, x in P3, q in Pb.
formula: d_{P3-v-q}(x) - d_{Pb-v}(x) + d_{Pb-x-v}(q) - d_{P3-v}(q)."""
import random, networkx as nx
random.seed(7); T = bad = 0
for _ in range(20000):
    n = random.randint(7, 13); G = nx.gnp_random_graph(n, random.uniform(0.3, 0.8), seed=random.randint(0, 10**9))
    part = {u: random.randint(0, 2) for u in G}; v = random.randrange(n)
    xs = [u for u in G if u != v and part[u] == 1]; qs = [u for u in G if u != v and part[u] == 2]
    if not xs or not qs: continue
    x, q = random.choice(xs), random.choice(qs)
    sig = lambda P: sum(1 for a, b in G.edges() if v not in (a, b) and P[a] == P[b])
    P2 = dict(part); P2[x] = 2; P2[q] = 1
    d = lambda u, p, minus=(): sum(1 for w in G[u] if w != v and w not in minus and part[w] == p)
    f = d(x, 2, [q]) - d(x, 1) + d(q, 1, [x]) - d(q, 2)
    T += 1; bad += (sig(P2) - sig(part) != f)
print('tests', T, 'mismatches', bad)
