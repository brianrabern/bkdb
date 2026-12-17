"""Check the sigma bookkeeping of the two-for-one swap on random graphs and random partitions (no minimality involved):
before: x active, parts (Pa, Pb, P3) of V - x;  after: z active, parts (Pa - y, Pb - y, P3 - z + x + y) of V - z.
Formula: sigma' - sigma = -d_own(y) - d_3(z) + d_{3-z}(x) + d_{3-z}(y) + [x~y]."""
import random, itertools, networkx as nx
random.seed(1); bad = 0; T = 0
for _ in range(20000):
    n = random.randint(8, 14); G = nx.gnp_random_graph(n, random.uniform(0.3, 0.8), seed=random.randint(0, 10**9))
    part = {u: random.randint(0, 2) for u in G}; x = random.randrange(n)
    zs = [u for u in G[x] if part[u] == 2]; ys = [u for u in G if u != x and part[u] != 2]
    if not zs or not ys: continue
    z = random.choice(zs); y = random.choice(ys)
    def sigma(parts): return sum(1 for a, b in G.edges() if a in parts and b in parts and parts[a] == parts[b])
    before = {u: p for u, p in part.items() if u != x}
    after = {u: p for u, p in part.items() if u not in (x, z)}; after[x] = 2; after[y] = 2
    d = lambda u, p, minus=(): sum(1 for w in G[u] if w not in minus and w != x and part[w] == p)
    formula = -d(y, part[y]) - d(z, 2) + d(x, 2, [z]) + d(y, 2, [z]) + (1 if G.has_edge(x, y) else 0)
    T += 1; bad += (sigma(after) - sigma(before) != formula)
print('tests', T, 'mismatches', bad)
