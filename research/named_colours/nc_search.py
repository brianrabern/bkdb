# Search for a counterexample to the named-colours statement (docs/TOWARD_BK9.md, section 29).
#
# Statement: G has maximum degree <= 9 and no K9; c is a partial map from vertices of degree <= 8 to
# colours 0..7 whose classes are independent ("indep") or induce a matching ("matching"). Claim: G has a
# proper 8-colouring phi with phi(v) != c(v) wherever c is defined.
#
# For one graph the script decides "for every admissible c there is such a phi" by a counterexample-guided
# loop: an outer SAT solver proposes c, an inner one looks for phi; each phi found becomes the clause
# "c must forbid phi(v) at some low vertex v". Outer unsatisfiable = the statement HOLDS for this graph.
#
# usage: python3 nc_search.py OUT.json SECONDS_PER_GRAPH OVERALL_SECONDS FAMILY
#        FAMILY is "cliques" (necklaces of 8-cliques, 5-cycle blow-ups) or "gadgets" (with K9-e and K7vE3)
# needs: python-sat
import itertools, time, random, json, sys
from multiprocessing import Pool
from pysat.solvers import Cadical153, Glucose4


def info(n, E):
    deg = [0] * n
    adj = [set() for _ in range(n)]
    for u, v in E:
        deg[u] += 1; deg[v] += 1; adj[u].add(v); adj[v].add(u)
    return deg, adj


def has_k9(n, adj):
    def ext(size, P):
        if size == 9: return True
        if size + len(P) < 9: return False
        for v in list(P):
            if ext(size + 1, P & adj[v]): return True
            P = P - {v}
        return False
    return ext(0, set(range(n)))


def norm(E):
    return {(min(u, v), max(u, v)) for u, v in E if u != v}


def units_graph(units, seed, fill=1.0, le_one=True):
    """Disjoint units joined by random edges within degree 9.
    K8: an 8-clique. K9e: K9 minus an edge (its two ends get the same colour).
    K7E3: K7 joined to three independent vertices (the three get the same colour).
    le_one: no vertex gets two neighbours in the same other unit."""
    rnd = random.Random(seed); E = set(); owner = []; n = 0
    for t, u in enumerate(units):
        if u == 'K8':
            vs = list(range(n, n + 8)); n += 8
            E |= {(a, b) for a in vs for b in vs if a < b}
        elif u == 'K9e':
            vs = list(range(n, n + 9)); n += 9
            E |= {(a, b) for a in vs for b in vs if a < b and not (a == vs[0] and b == vs[1])}
        elif u == 'K7E3':
            vs = list(range(n, n + 10)); n += 10
            E |= {(a, b) for a in vs for b in vs if a < b and not (a in vs[:3] and b in vs[:3])}
        else:
            raise ValueError(u)
        owner += [t] * len(vs)
    deg, adj = info(n, E)
    stubs = [v for v in range(n) for _ in range(9 - deg[v])]
    rnd.shuffle(stubs)
    tries = 0
    while len(stubs) > 1 and tries < 4000:
        tries += 1
        i, j = rnd.sample(range(len(stubs)), 2)
        u, v = stubs[i], stubs[j]
        if owner[u] == owner[v] or (min(u, v), max(u, v)) in E: continue
        if le_one and (any(owner[x] == owner[v] for x in adj[u] if owner[x] != owner[u])
                       or any(owner[x] == owner[u] for x in adj[v] if owner[x] != owner[v])): continue
        if rnd.random() <= fill:
            E.add((min(u, v), max(u, v))); adj[u].add(v); adj[v].add(u)
        for k in sorted((i, j), reverse=True): stubs.pop(k)
    return n, E


def c5_blow(sizes):
    V = [(i, a) for i in range(5) for a in range(sizes[i])]
    idx = {v: k for k, v in enumerate(V)}
    E = set()
    for x in V:
        for y in V:
            if x < y and (x[0] == y[0] or (x[0] - y[0]) % 5 in (1, 4)): E.add((idx[x], idx[y]))
    return len(V), norm(E)


def test(job):
    name, n, E, mode, tlimit = job
    E = norm(E); deg, adj = info(n, E)
    if max(deg) > 9: return dict(graph=name, mode=mode, status='SKIP degree')
    if has_k9(n, adj): return dict(graph=name, mode=mode, status='SKIP K9')
    low = [v for v in range(n) if deg[v] <= 8]
    y = lambda v, k: 1 + v * 8 + k
    inner = Cadical153()
    for v in range(n):
        inner.add_clause([y(v, k) for k in range(8)])
        for k in range(8):
            for l in range(k + 1, 8): inner.add_clause([-y(v, k), -y(v, l)])
    for u, v in E:
        for k in range(8): inner.add_clause([-y(u, k), -y(v, k)])
    if not inner.solve(): return dict(graph=name, mode=mode, status='NOT 8-COLOURABLE (!)', n=n)
    pos = {v: i for i, v in enumerate(low)}
    x = lambda v, k: 1 + pos[v] * 8 + k
    outer = Glucose4()
    for v in low:
        for k in range(8):
            for l in range(k + 1, 8): outer.add_clause([-x(v, k), -x(v, l)])
    if mode == 'indep':
        for u, v in E:
            if u in pos and v in pos:
                for k in range(8): outer.add_clause([-x(u, k), -x(v, k)])
    elif mode == 'matching':
        for v in low:
            nb = [u for u in adj[v] if u in pos]
            for a, b in itertools.combinations(nb, 2):
                for k in range(8): outer.add_clause([-x(v, k), -x(a, k), -x(b, k)])
    it = 0; t0 = time.time(); status = 'UNDECIDED (time)'; cex = None
    while time.time() - t0 < tlimit:
        if not outer.solve(): status = 'HOLDS'; break
        m = set(l for l in outer.get_model() if l > 0)
        c = {v: k for v in low for k in range(8) if x(v, k) in m}
        if inner.solve(assumptions=[-y(v, k) for v, k in c.items()]):
            mm = set(l for l in inner.get_model() if l > 0)
            phi = [next(k for k in range(8) if y(v, k) in mm) for v in range(n)]
            outer.add_clause([x(v, phi[v]) for v in low]); it += 1
        else:
            status = 'COUNTEREXAMPLE'; cex = {str(v): k for v, k in c.items()}; break
    r = dict(graph=name, mode=mode, n=n, edges=len(E), low=len(low), status=status, iterations=it,
             seconds=round(time.time() - t0, 1))
    if cex is not None: r['c'] = cex; r['E'] = sorted(E)
    return r


def jobs_for(family, T):
    jobs = []
    if family == 'cliques':
        for sizes in ([3, 3, 3, 3, 3], [3, 3, 3, 3, 4]):
            n, E = c5_blow(sizes)
            for mode in ('indep', 'matching'): jobs.append(('C5 blow-up %s' % sizes, n, E, mode, T))
        fam = [(['K8', 'K8'], 6), (['K8', 'K8', 'K8'], 8), (['K8'] * 4, 6)]
        modes = ('indep', 'matching')
    else:
        fam = [(['K9e', 'K8'], 6), (['K9e', 'K9e'], 6), (['K7E3', 'K8'], 6), (['K7E3', 'K9e'], 6),
               (['K7E3', 'K7E3'], 6), (['K9e', 'K8', 'K8'], 4), (['K7E3', 'K8', 'K8'], 4),
               (['K7E3', 'K9e', 'K8'], 4)]
        modes = ('indep',)
    for units, reps in fam:
        for s in range(reps):
            for fill, lo in ((1.0, True), (0.6, True), (1.0, False)):
                n, E = units_graph(units, 1000 * len(units) + s, fill, lo)
                nm = '%s seed %d fill %.1f %s' % ('+'.join(units), s, fill,
                                                  'one contact per unit' if lo else 'free contacts')
                for mode in modes: jobs.append((nm, n, E, mode, T))
    return jobs


if __name__ == '__main__':
    out = sys.argv[1]; T = float(sys.argv[2]); deadline = time.time() + float(sys.argv[3])
    jobs = jobs_for(sys.argv[4], T)
    res = []
    with Pool(4) as pool:
        itr = pool.imap_unordered(test, jobs)
        for _ in range(len(jobs)):
            try:
                r = itr.next(timeout=max(1, deadline - time.time()))
            except Exception:
                break
            res.append(r)
            json.dump(dict(jobs=len(jobs), done=res), open(out, 'w'))
        pool.terminate()
    json.dump(dict(jobs=len(jobs), done=res, finished=True), open(out, 'w'))
