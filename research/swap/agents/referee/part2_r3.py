#!/usr/bin/env python3
"""Round 3, Part 2: on the small-graph data, count pure twins on active cycles of length >= 5 and, among them, those
with a club-mate w ~ y that is a blocker (N_Z(w) neither empty nor {z,z'}), i.e. the hypotheses of the Mate-twin Lemma.
Scans both the Pi-minimum (size-first) and the plain sigma-minimum partitions of: named graphs, struct seed 1 (150),
random seed 1 (120).  y = special vertex with exactly two non-adjacent neighbours z, z' in the 2-part t."""
import sys, collections, random
import networkx as nx
import run, check, run2
from check import Inst, enum, bits, pc
def scan(inst, P, t, cnt):
    adj, r, s = inst.adj, inst.r, len(inst.r)
    for v, sig, S in P:
        nbt = adj[v] & S[t]
        if pc(nbt) != 2: continue
        z1, z2 = bits(nbt)
        if adj[z1] >> z2 & 1: continue
        cnt['active cycles of length >= 5 (y, partition)'] += 1
        Z = inst.comp_of(z1, S[t])
        for b in range(s):
            if b == t or r[b] < 3: continue
            for x in bits(S[b] & adj[v]):
                if adj[x] & S[t] != nbt: continue
                own = adj[x] & S[b]
                if pc(own) != 2 or inst.comp_of(x, S[b]) != (own | 1 << x): continue
                m1, m2 = bits(own)
                if not adj[m1] >> m2 & 1: continue
                cnt['pure twins (x in a K3 component, N_t(x) = {z,y,z\'})'] += 1
                mates_y = [w for w in (m1, m2) if adj[w] >> v & 1]
                if mates_y: cnt['... with a mate adjacent to y'] += 1
                bl = [w for w in mates_y if (adj[w] & Z) and (adj[w] & Z) != nbt]
                if bl:
                    cnt['... with a blocker mate adjacent to y'] += 1
                    if pc(adj[v] & S[b]) >= 4: cnt['... and y has >= 4 neighbours in x\'s part (all Mate-twin hypotheses)'] += 1
def do(name, G, r, tot):
    n = G.number_of_nodes(); edges = sorted(tuple(sorted(e)) for e in G.edges()); inf = check.info(n, edges)
    if not inf['vertex_critical'] or inf['chi'] != sum(r) + 1 or 2 not in r or max(r) < 3: return
    inst = Inst(n, edges, r, name); t = list(r).index(2)
    scan(inst, run2.enum2(inst, t)[2], t, tot['Pi']); scan(inst, enum(inst)[1], t, tot['sigma']); tot['n']['instances'] += 1
tot = {'Pi': collections.Counter(), 'sigma': collections.Counter(), 'n': collections.Counter()}
for name, G, rs in run.NAMED:
    for r in rs: do(name, G, r, tot)
for name, G, chi in run.gen_struct(1, 150):
    for rv in run.rvecs(chi - 1, 3): do(name, G, rv, tot)
rnd = random.Random(1); seen = set(); done = 0
while done < 120:
    n0 = rnd.randint(9, 15); p = rnd.choice([0.4, 0.5, 0.6, 0.7, 0.8, 0.85, 0.9])
    G0 = nx.gnp_random_graph(n0, p, seed=rnd.randint(0, 10**9))
    k, edges = run.crit_sub(n0, sorted(tuple(sorted(e)) for e in G0.edges()))
    if k < 7 or k > 13: continue
    G = nx.Graph(); G.add_nodes_from(range(k)); G.add_edges_from(edges); chi = check.info(k, edges)['chi']
    if chi < 5 or nx.density(G) == 1: continue
    key = nx.weisfeiler_lehman_graph_hash(G)
    if key in seen: continue
    seen.add(key); done += 1
    for r in run.rvecs(chi - 1, 3 if k > 11 else 4): do('rnd', G, r, tot)
print('instances with a 2-part and a part >= 3:', tot['n']['instances'])
for tag in ('Pi', 'sigma'):
    print('%s-minimum partitions:' % tag)
    for k in ['active cycles of length >= 5 (y, partition)', 'pure twins (x in a K3 component, N_t(x) = {z,y,z\'})', '... with a mate adjacent to y', '... with a blocker mate adjacent to y', '... and y has >= 4 neighbours in x\'s part (all Mate-twin hypotheses)']:
        print('   %-75s %d' % (k, tot[tag][k]))
