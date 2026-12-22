"""Dependency graph of BK9.borodin_kostochka_nine (bkdb 1428277, proofs/bk9).

graph.txt was printed by the Konigsberg workflow "analyse external BK9 proof" (run 51191720636):
  N <index> <T|D|O> <module> <name>      a visible project declaration used by the final theorem
  E <index> <indices...>                 the visible project declarations it uses directly
T = theorem, D = definition, O = other (structures, constructors, ...).
This script prints the size of the dependency cone of each theorem and the bottlenecks
(immediate dominators): theorems through which everything below them is used.
Run:  python3 analyse_graph.py [graph.txt]
"""
import collections
import functools
import sys

path = sys.argv[1] if len(sys.argv) > 1 else __file__.rsplit("/", 1)[0] + "/graph.txt"
N, E = {}, {}
for line in open(path):
    p = line.split()
    if p[0] == "N":
        N[int(p[1])] = (p[2], p[3], p[4])
    else:
        E[int(p[1])] = [int(x) for x in p[2:]]
name = {i: v[2] for i, v in N.items()}
idx = {v: k for k, v in name.items()}
T = [i for i in N if N[i][0] == "T"]
root = idx["BK9.borodin_kostochka_nine"]
print("nodes", len(N), "| theorems", len(T), "| definitions", sum(1 for i in N if N[i][0] == "D"),
      "| other", sum(1 for i in N if N[i][0] == "O"), "| edges", sum(len(v) for v in E.values()))

# reachability by fixed point on bitsets (inductive types and their constructors form small cycles)
bit = {u: 1 << u for u in N}
changed = True
while changed:
    changed = False
    for u in N:
        b = bit[u]
        for w in E[u]:
            b |= bit[w]
        if b != bit[u]:
            bit[u] = b
            changed = True
tmask = sum(1 << i for i in T)
cone = {u: bin(bit[u] & tmask).count("1") for u in N}

# immediate dominators from the root (iterative algorithm on a DFS order)
order, seen = [], set()
stack = [(root, iter(E[root]))]
seen.add(root)
while stack:
    u, it = stack[-1]
    for w in it:
        if w not in seen:
            seen.add(w)
            stack.append((w, iter(E[w])))
            break
    else:
        order.append(u)
        stack.pop()
rpo = order[::-1]
pos = {u: i for i, u in enumerate(rpo)}
preds = collections.defaultdict(list)
for u in order:
    for w in E[u]:
        preds[w].append(u)
idom = {root: root}


def inter(a, b):
    while a != b:
        while pos[a] > pos[b]:
            a = idom[a]
        while pos[b] > pos[a]:
            b = idom[b]
    return a


changed = True
while changed:
    changed = False
    for u in rpo[1:]:
        ps = [p for p in preds[u] if p in idom]
        if not ps:
            continue
        new = functools.reduce(inter, ps)
        if idom.get(u) != new:
            idom[u] = new
            changed = True
sub = collections.Counter()
for u in order:
    if N[u][0] != "T":
        continue
    v = u
    while True:
        sub[v] += 1
        if v == root:
            break
        v = idom[v]

if __name__ == "__main__":
    lim = int(sys.argv[2]) if len(sys.argv) > 2 else 120
    print("theorems in the cone of the final theorem:", cone[root])
    print("\nbottlenecks: theorems that alone carry at least", lim, "theorems (dominated, cone, name, module)")
    for u, c in sorted(sub.items(), key=lambda kv: -kv[1]):
        if c >= lim and N[u][0] == "T":
            print("  %5d %5d  %s   [%s]" % (c, cone[u], name[u].replace("BK9.", "", 1), N[u][1]))
    print("\nused theorems from the earlier packages:")
    for pref in ("Reverse", "Hyper", "K6Free", "Branch"):
        us = [name[i].replace("BK9.", "", 1) for i in T if N[i][1].startswith(pref + ".")]
        print(" ", pref, len(us), us[:14])
    bymod = collections.Counter(N[i][1].split(".")[0] if "." in N[i][1] else "(top)" for i in T)
    print("\nused theorems by directory:", dict(bymod))
