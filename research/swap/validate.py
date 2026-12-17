"""Ground-truth check of the swap inequalities on a real critical graph: C5[K3] (chi = Delta = 8), r = (3,2,2).
Enumerates every admissible partition of G - v (parts 3-, 2-, 2-colourable), takes the sigma-minimum ones, and tests
  F6   single-vertex minimality
  T41  two-for-one swap (Landon's destroy-lemma move, see README.md)
on every minimum partition and every choice of vertices.  Any violation would mean the formulas are wrong."""
import itertools, networkx as nx
G = nx.lexicographic_product(nx.cycle_graph(5), nx.complete_graph(3)); G = nx.convert_node_labels_to_integers(G)
n = G.number_of_nodes(); adj = [set(G[i]) for i in range(n)]; R = (3, 2, 2); v = 0
def colourable(S, k):
    S = list(S)
    def rec(i, col):
        if i == len(S): return True
        for c in range(k):
            if all(col.get(u) != c for u in adj[S[i]]):
                col[S[i]] = c
                if rec(i + 1, col): return True
                del col[S[i]]
            if c not in col.values(): break
        return False
    return rec(0, {})
def edges(S): return sum(1 for a, b in itertools.combinations(S, 2) if b in adj[a])
rest = [u for u in range(n) if u != v]; best = None; mins = []
c3 = {}; c2 = {}
for A in itertools.combinations(rest, 6):
    if not colourable(A, 3): continue
    r2 = [u for u in rest if u not in A]
    for B in itertools.combinations(r2, 4):
        C = tuple(u for u in r2 if u not in B)
        if B not in c2: c2[B] = colourable(B, 2)
        if C not in c2: c2[C] = colourable(C, 2)
        if not (c2[B] and c2[C]): continue
        s = edges(A) + edges(B) + edges(C)
        if best is None or s < best: best, mins = s, []
        if s == best: mins.append((set(A), set(B), set(C)))
print('min sigma', best, 'minimum partitions', len(mins))
viol6 = viol41 = tests41 = act_cycles = 0
for parts in mins:
    d = lambda u, i, minus=(): len((adj[u] & parts[i]) - set(minus))
    homes = [j for j in range(3) if d(v, j) == R[j]]              # v can be the active vertex of part j
    for j in homes:
        comp = nx.node_connected_component(G.subgraph(parts[j] | {v}), v)
        if R[j] == 2 and len(comp) >= 5: act_cycles += 1
        for y in rest:                                             # F6 with active vertex v in part j
            a = next(i for i in range(3) if y in parts[i])
            for b in range(3):
                if b == a: continue
                db = d(y, b); own = d(y, a)                        # v is not in any part set, so P - v is automatic
                if db < R[b] and db < own: viol6 += 1
        for c in range(3):                                         # T41: target 2-part c, x = v active in part j != c
            if c == j or R[c] != 2: continue
            for z in adj[v] & parts[c]:
                dxz = d(v, c, [z])
                if dxz > 1: continue
                for y in rest:
                    if y in parts[c]: continue
                    a = next(i for i in range(3) if y in parts[i])
                    q = d(y, c, [z]) + (1 if y in adj[v] else 0)
                    if q > 1: continue
                    tests41 += 1
                    if d(y, a) + d(z, c) > dxz + q: viol41 += 1
print('active long cycles seen', act_cycles, '| F6 violations', viol6, '| T41 tests', tests41, 'violations', viol41)
