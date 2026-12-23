"""Split a high-cliques search (high_cliques2.py) into parts and run the parts in parallel.

The variables fixed are the adjacencies between lows and highs, in the order
    (high 0, low 0), (high 1, low 0), ..., (high h-1, low 0), (high 0, low 1), ...
A cube is a string of 0s and 1s fixing the first len(cube) of them. From each root cube the script walks the
binary tree `bits` levels down, dropping a branch as soon as the model WITHOUT the criticality clauses has no
solution under it (then the full model has none either). The cubes that survive ("live") are searched one by
one with the full model. Root cubes, dropped branches and live cubes together cover every assignment once, so
the search is complete when every live cube is exhausted. `python3 high_cliques_split.py check ...` verifies
that cover from the printed lines.

  plan  n sizes bits [roots-file]                         count live cubes
  run   n sizes bits part parts budget cap [roots-file]   search the live cubes with index = part mod parts
  check n sizes bits files... [-- roots-file]             read CUBE lines, report what is left

budget: seconds for the whole job; cap: seconds per cube. A cube over its cap is stopped and reported as
timeout; split it further in a later round by listing it in a roots file (one cube per line).
"""
import multiprocessing as mp
import os
import random
import sys
import time

import high_cliques2 as H

# Model switches for control runs only, e.g. HC_OPTS="ore=0,lemmaF=0" (the known small graphs are 5-Ore).
OPTS = {k: v == "1" for k, v in (x.split("=") for x in os.environ.get("HC_OPTS", "").split(",") if x)}


def order(n, h):
    return [(k, h + r) for r in range(n - h) for k in range(h)]


def lits(n, sizes, cube):
    h = sum(sizes)
    return [(k, v, c == "1") for (k, v), c in zip(order(n, h), cube)]


def live_cubes(n, sizes, bits, roots=("",)):
    """(live, dead): cubes bits levels below a root that the weak model allows, and the branches it refutes."""
    h = sum(sizes)
    s, E, e = H.build(n, sizes, crit=False, **OPTS)
    var = [e(k, v) for k, v in order(n, h)]
    live, dead = [], []

    def ok(cube):
        return s.solve(assumptions=[var[i] if c == "1" else -var[i] for i, c in enumerate(cube)])

    for root in roots:
        stack = [root]
        target = len(root) + bits
        while stack:
            c = stack.pop()
            if not ok(c):
                dead.append(c)
            elif len(c) == target:
                live.append(c)
            else:
                stack += [c + "1", c + "0"]
    s.delete()
    return sorted(live), sorted(dead)


def one(n, sizes, cube, cap, q):
    t = time.time()
    status, tried, kc, found = H.search(n, sizes, tlimit=cap, assume=lits(n, sizes, cube), **OPTS)
    q.put((cube, status, tried, [[sorted(x) for x in g] for g in found], int(time.time() - t)))


def run(n, sizes, cubes, budget, cap, workers):
    t0 = time.time()
    todo = list(cubes)
    running = {}
    q = mp.Queue()
    done = {}

    def emit(cube, status, tried, found, secs):
        done[cube] = status
        print("CUBE", cube or "-", status, "candidates", tried, "graphs", len(found), "secs", secs, flush=True)
        for g in found:
            print("GRAPH", cube or "-", g, flush=True)

    while todo or running:
        now = time.time()
        while todo and len(running) < workers and now - t0 < budget - 30:
            c = todo.pop(0)
            p = mp.Process(target=one, args=(n, sizes, c, cap, q))
            p.start()
            running[c] = (p, now)
        if not running:
            break
        try:
            res = q.get(timeout=5)
            emit(*res)
            running.pop(res[0])[0].join()
        except Exception:
            pass
        now = time.time()
        for c, (p, ts) in list(running.items()):
            if c in done:
                continue
            if now - ts > cap + 300 or now - t0 > budget:
                p.terminate()
                p.join()
                running.pop(c)
                emit(c, "timeout", -1, [], int(now - ts))
            elif not p.is_alive() and q.empty():
                time.sleep(1)
                if q.empty():
                    running.pop(c)
                    emit(c, "crashed", -1, [], int(now - ts))
    for c in todo:
        emit(c, "notrun", 0, [], 0)
    return done


def read_roots(path):
    return [ln.strip().replace("-", "") for ln in open(path) if ln.strip() and not ln.startswith("#")]


if __name__ == "__main__":
    mode, n = sys.argv[1], int(sys.argv[2])
    sizes = tuple(int(x) for x in sys.argv[3].split(","))
    bits = int(sys.argv[4])
    rest = sys.argv[5:]
    if mode == "plan":
        roots = read_roots(rest[0]) if rest else [""]
        live, dead = live_cubes(n, sizes, bits, roots)
        print("PLAN n", n, "sizes", sizes, "roots", len(roots), "bits", bits, "live", len(live), "dead", len(dead))
    elif mode == "run":
        part, parts, budget, cap = (int(x) for x in rest[:4])
        roots = read_roots(rest[4]) if len(rest) > 4 else [""]
        live, dead = live_cubes(n, sizes, bits, roots)
        random.Random(12345).shuffle(live)
        mine = live[part::parts]
        print("PLAN n", n, "sizes", sizes, "roots", len(roots), "bits", bits, "live", len(live), "dead", len(dead),
              "| part", part, "of", parts, "cubes", len(mine), flush=True)
        done = run(n, sizes, mine, budget, cap, os.cpu_count() or 2)
        left = sum(1 for v in done.values() if v != "exhausted")
        print("PART n", n, "sizes", sizes, "part", part, "of", parts, "| cubes", len(mine), "| not exhausted", left,
              flush=True)
    elif mode == "check":
        files = rest[:rest.index("--")] if "--" in rest else rest
        roots = read_roots(rest[rest.index("--") + 1]) if "--" in rest else [""]
        live, dead = live_cubes(n, sizes, bits, roots)
        status, graphs = {}, []
        for f in files:
            for ln in open(f):
                w = ln.split()
                if w[:1] == ["CUBE"]:
                    c = w[1].replace("-", "")
                    if status.get(c) != "exhausted":
                        status[c] = w[2]
                elif w[:1] == ["GRAPH"]:
                    graphs.append(ln.strip())
        left = [c for c in live if status.get(c) != "exhausted"]
        extra = [c for c in status if c not in set(live)]
        print("CHECK n", n, "sizes", sizes, "| live", len(live), "| exhausted", len(live) - len(left), "| left",
              len(left), "| lines for other cubes", len(extra), "| graphs", len(graphs))
        for c in left:
            print(c, status.get(c, "missing"))
        for g in graphs:
            print(g)
