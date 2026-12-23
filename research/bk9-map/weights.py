"""Lines of Lean per line of the skeleton (docs/BK9_SKELETON.md), from ranges.txt.
A declaration is put in the first block, in the order below, whose interface theorem depends on it."""
import collections, os, sys
here = os.path.dirname(os.path.abspath(__file__))
R, E = {}, {}
for line in open(os.path.join(here, "ranges.txt")):
    p = line.split()
    if p[0] == "R":
        R[int(p[1])] = dict(used=p[2] == "1", kind=p[3], mod=p[4], a=int(p[5]), b=int(p[6]), name=p[7])
    elif p[0] == "E":
        E[int(p[1])] = [int(x) for x in p[2:]]
idx = {r["name"]: i for i, r in R.items()}
# outermost items
owner = {}
for m in {r["mod"] for r in R.values()}:
    ids = sorted((i for i in R if R[i]["mod"] == m), key=lambda i: (R[i]["a"], -R[i]["b"]))
    cur, end = None, -1
    for i in ids:
        if R[i]["a"] > end:
            cur, end = i, R[i]["b"]
        else:
            end = max(end, R[i]["b"])
            R[cur]["b"] = end
        owner[i] = cur
def cone(name):
    seen, stack = set(), [idx[name]]
    while stack:
        x = stack.pop()
        if x in seen: continue
        seen.add(x); stack.extend(E.get(x, []))
    return {owner[x] for x in seen}
blocks = [
 ("3  Kostochka-Yancey and critical graphs", ["BK9.V3.CriticalOn.density_bound"]),
 ("2,4  local facts and the filled partition", ["BK9.V3.Partition.filled_exists"]),
 ("5,6  one side stuck; reference state; the count", ["BK9.V3.Partition.MovingSystem.exists_of_minimum"]),
 ("7a  the graph-theoretic theorem", ["BK9.V3.Static.impossible"]),
 ("7b  every witness is 5-Ore, low splits", ["BK9.V3.Partition.Joint.witness_ore", "BK9.V3.Partition.Joint.witness_descent"]),
 ("8  the matching", ["BK9.V3.Partition.MovingSystem.partner_unique"]),
 ("9a  inputs of the end", ["BK9.V3.Partition.MovingSystem.later_comparisons", "BK9.V3.Partition.MovingSystem.label_tests",
     "BK9.V3.Partition.MovingSystem.reentry", "BK9.V3.Partition.MovingSystem.display_inputs"]),
 ("9b  the final assignment and contradiction", ["BK9.borodin_kostochka_nine", "BK9.borodin_kostochka_nine_finite", "BK9.nine_clique_of_chromaticNumber"]),
]
done, tot_l, tot_t = set(), 0, 0
print("%-52s %8s %9s" % ("skeleton line", "lines", "theorems"))
for label, names in blocks:
    c = set().union(*(cone(n) for n in names)) - done
    done |= c
    lines = sum(R[i]["b"] - R[i]["a"] + 1 for i in c)
    thms = sum(1 for i in c if R[i]["kind"] == "T")
    tot_l += lines; tot_t += thms
    print("%-52s %8d %9d" % (label, lines, thms))
print("%-52s %8d %9d" % ("total (declarations only)", tot_l, tot_t))
if len(sys.argv) > 1:
    big = sorted(((R[i]["b"] - R[i]["a"] + 1, R[i]["name"].split("BK9.")[-1], R[i]["mod"]) for i in done if R[i]["kind"] == "T"), reverse=True)[:12]
    print("\nlongest proofs (lines):")
    for l, n, m in big: print("  %4d  %s  [%s]" % (l, n, m))
