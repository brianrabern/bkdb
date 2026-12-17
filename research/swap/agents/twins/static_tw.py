"""Static closure around an active odd cycle in a minimum (r1,r2,r3)-partition (see README.md in this folder).

No move history and no "each vertex moves once" rule: every partition reached from a minimum partition by moves
is minimum, so the facts F1-F6 hold in every state of the explored tree. Unnamed vertices never change part.
UNSAT  => no minimum partition of a counterexample has an active induced cycle of length L in the 2-part.
SAT    => a local structure consistent with every encoded fact (printed / dumped).

usage: python3 static.py [M=32] [L=5] [LEVEL=2|3] [TL=600] [R=3,3,2] [DELTA=9] [OPTS=l6a,all2,f6sym,f6all]
"""
import sys, json, time, itertools
from ortools.sat.python import cp_model

def build(M=50, R=(3, 3, 2), DELTA=9, L=5, LEVEL=2, opts=()):
    m = cp_model.CpModel(); P = range(3); V = range(M)
    E = {}
    for i in V:
        for k in V:
            if i < k: E[i, k] = E[k, i] = m.NewBoolVar(f'e{i}_{k}')
    Bp = {(i, p): m.NewBoolVar(f'b{i}_{p}') for i in V for p in P}
    for i in V: m.AddExactlyOne(Bp[i, p] for p in P)
    U = {(i, p): m.NewIntVar(0, DELTA, f'u{i}_{p}') for i in V for p in P}     # neighbours outside the pool, by part
    N = {}
    for i in V:
        for k in V:
            if i != k:
                for p in P:
                    n = m.NewBoolVar('')
                    m.AddBoolAnd([E[i, k], Bp[k, p]]).OnlyEnforceIf(n)
                    m.AddBoolOr([E[i, k].Not(), Bp[k, p].Not()]).OnlyEnforceIf(n.Not())
                    N[i, k, p] = n
    d0 = {(i, p): sum(N[i, k, p] for k in V if k != i) + U[i, p] for i in V for p in P}
    TYPEB = 'typeB' in opts; UNSAFE = 'unsafe' in opts or TYPEB
    NF = (L + 1) if TYPEB else (2 * L - 1) if UNSAFE else L + R[0]         # always-real slots: C and T0, or C and the refillers
    used = {i: (True if i < NF else m.NewBoolVar(f'used{i}')) for i in V}
    full = m.NewBoolVar('full')                    # every pool slot is a real vertex
    supports = {i: [] for i in V}
    for i in V:
        tot = sum(d0[i, p] for p in P)
        if used[i] is True: m.Add(tot <= DELTA); m.Add(tot >= DELTA - 1)           # critical: degree >= chi-1
        else:
            m.Add(tot <= DELTA).OnlyEnforceIf(used[i]); m.Add(tot >= DELTA - 1).OnlyEnforceIf(used[i])
            m.AddImplication(full, used[i])
            for k in V:
                if k != i: m.AddImplication(E[i, k], used[i])                       # dummies have no edges

    def imp(conds, concl):                      # clause: AND(conds) => OR(concl); python bools are simplified
        lits = []
        for c in conds:
            if c is True: continue
            if c is False or c is None: return
            lits.append(c.Not())
        for c in concl:
            if c is True: return
            if c is False or c is None: continue
            lits.append(c)
        m.AddBoolOr(lits)

    def cl(conds): return [c for c in conds if c is not True]

    def dS(moved, i, p):                        # number of neighbours of i in part p after the fixed moves
        e = d0[i, p]
        for mv, (fr, to) in moved.items():
            if mv == i: continue
            if fr == p: e = e - E[i, mv]
            if to == p: e = e + E[i, mv]
        return e

    def inp(moved, k, p): return (moved[k][1] == p) if k in moved else Bp[k, p]

    def eqlit(expr, val):
        b = m.NewBoolVar(''); m.Add(expr == val).OnlyEnforceIf(b); m.Add(expr != val).OnlyEnforceIf(b.Not()); return b

    def F6(moved, cond, vs, skip):
        """single-vertex minimality: y != active vertex v, y in part a, b != a:  d_{P_b - v}(y) >= r_b  or  >= d_{P_a - v}(y)."""
        for v, vq, vc in vs:                    # candidate active vertices: (vertex, its part, extra condition)
            for y in V:
                if y == v or y in skip: continue
                for a in P:
                    ia = inp(moved, y, a)
                    if ia is False: continue
                    ia = [ia, used[y]]
                    own = dS(moved, y, a) - (E[y, v] if a == vq else 0)
                    for b in P:
                        if b == a: continue
                        db = dS(moved, y, b) - (E[y, v] if b == vq else 0)
                        g1 = m.NewBoolVar(''); g2 = m.NewBoolVar('')
                        m.Add(db >= R[b]).OnlyEnforceIf(g1); m.Add(db >= own).OnlyEnforceIf(g2)
                        imp(cond + [vc] + ia, [g1, g2])

    def state(moved, x, q, cond, S=None, f6=True):
        """x (pool index) has just moved into part q; cond = literals under which this state exists.
        Members of the new active component may be unnamed only if the pool is full (BFS-prefix pool, see README)."""
        r = R[q]; cc = cl(cond)
        unn = m.NewBoolVar(''); m.Add(U[x, q] >= 1).OnlyEnforceIf(unn); m.Add(U[x, q] == 0).OnlyEnforceIf(unn.Not())
        imp(cond + [unn], [full])
        if 'hard' in opts: m.Add(U[x, q] == 0).OnlyEnforceIf(cc) if cc else m.Add(U[x, q] == 0)
        mem = {}
        for k in V:
            if k == x: continue
            ip = inp(moved, k, q)
            mem[k] = None if ip is False else (E[x, k] if ip is True else N[x, k, q])
        ks = [k for k in mem if mem[k] is not None]
        def under(c, extra=()):
            c2 = cl(cond + list(extra))
            return c.OnlyEnforceIf(c2) if c2 else c
        for p in P:                              # F3 for x
            if p != q: under(m.Add(dS(moved, x, p) >= R[p]))
        under(m.Add(dS(moved, x, q) == r))
        for k in ks:
            for p in P:                          # F3 for the named members
                if p != q: under(m.Add(dS(moved, k, p) >= R[p]), [mem[k]])
            under(m.Add(dS(moved, k, q) == r), [mem[k]])                         # degree r inside the active component
        if r >= 3:                               # active component is K_{r+1}, a full component of part q
            for k, k2 in itertools.combinations(ks, 2): imp(cond + [mem[k], mem[k2]], [E[k, k2]])
            for k in ks:
                under(m.Add(U[k, q] <= U[x, q]), [mem[k]])                           # k's unnamed q-neighbours are members too
                for w in V:
                    if w in (x, k): continue
                    imp(cond + [mem[k], E[k, w], inp(moved, w, q)], [E[x, w]])
        if S:                                    # Lemma 6(a): S = previous active K4 minus x is a full K3 component
            for y in ks:
                if y in S: continue
                for a, b, c in ((0, 1, 2), (0, 2, 1), (1, 2, 0)): imp(cond + [mem[y], E[y, S[a]], E[y, S[b]]], [E[y, S[c]]])
        if f6: F6(moved, cond, [(x, q, True)] + ([(k, q, mem[k]) for k in ks] if 'f6all' in opts else []), skip=())
        for k in ks:
            if used[k] is not True:
                z = m.NewBoolVar('')
                for c in cl(cond) + [mem[k]]: m.AddImplication(z, c)
                supports[k].append(z)
        return mem

    C = list(range(L))
    for i in C:
        m.Add(Bp[i, 2] == 1); m.Add(U[i, 2] == 0)
        for k in C:
            if i < k: m.Add(E[i, k] == (1 if (k - i) in (1, L - 1) else 0))      # induced cycle
        for k in V:
            if k not in C: imp([Bp[k, 2]], [E[i, k].Not()])                        # C is a full component of P3
        for p in (0, 1): m.Add(d0[i, p] >= R[p])
    F6({}, [], [(c, 2, True) for c in C], skip=())
    # WLOG c0 has exactly r1 neighbours in P1: T0 = pool vertices L..L+r1-1
    T0 = [] if UNSAFE else list(range(L, L + R[0]))
    m.Add(d0[0, 0] == R[0])
    for t in T0: m.Add(E[0, t] == 1); m.Add(Bp[t, 0] == 1)
    eq = {}; mem1 = {}
    for c in C:
        for p in (0, 1):
            eq[c, p] = eqlit(d0[c, p], R[p])
            mem1[c, p] = state({c: (2, p)}, c, p, [eq[c, p]])
    if UNSAFE:
        # Hypothesis "every unmoved slot is unsafe" (research/swap/SAFE_SLOT.md): c0 is the arrival; for i = 1..L-1 the
        # refiller x_i is a vertex of a K3 club of a 3-part adjacent to c_{i-1}, c_{i+1} and to no other cycle vertex
        # except possibly c_i.  Lemma 4: a club vertex with exactly two neighbours on the active cycle has d_P3 >= 4.
        jb = {}
        def j2(y):                                # literal: y has exactly two neighbours on C
            if y not in jb: jb[y] = eqlit(sum(E[y, c] for c in C), 2)
            return jb[y]
        def club(x, cond):                        # under cond, x is in a K3 full component of its 3-part
            for p in (0, 1):
                cp = cond + [Bp[x, p]]
                m.Add(d0[x, p] == 2).OnlyEnforceIf(cp); m.Add(U[x, p] == 0).OnlyEnforceIf(cp)
                for k in V:
                    if k == x or k in C: continue
                    ck = cp + [N[x, k, p]]
                    m.Add(d0[k, p] == 2).OnlyEnforceIf(ck); m.Add(U[k, p] == 0).OnlyEnforceIf(ck)
                    m.Add(d0[k, 2] >= 4).OnlyEnforceIf(ck + [j2(k)])                      # Lemma 4 for the mate
                    if used[k] is not True:
                        z = m.NewBoolVar('')
                        for c in ck: m.AddImplication(z, c)
                        supports[k].append(z)
                    for k2 in V:
                        if k2 <= k or k2 == x or k2 in C: continue
                        imp(ck + [N[x, k2, p]], [E[k, k2]])
                        for c in C:                # Lemma 6(a): a cycle vertex with two neighbours in the club sees all of it
                            for a, b, d in ((x, k, k2), (x, k2, k), (k, k2, x)): imp(ck + [N[x, k2, p], E[c, a], E[c, b]], [E[c, d]])
        if TYPEB:
            # one refiller of type B with no other P3-neighbour: x = slot L is a club vertex whose P3-neighbourhood is
            # exactly {c1, c2, c3} (three consecutive cycle vertices; c2 is not adjacent to the arrival c0: Rabern's rule)
            x = L; m.Add(Bp[x, 2] == 0); m.Add(d0[x, 2] == 3)
            for j in range(L): m.Add(E[x, C[j]] == (1 if j in (1, 2, 3) else 0))
            club(x, [])
        if TYPEB and 'tw' in opts:
            # T2 (REPORT.md): z = c1 and z' = c3 are not both joined to x's club; and if z' is adjacent to a mate of x
            # (so joined to the club), the other P_b-neighbours of z form a K3 full component with no neighbour z'.
            x = L
            for p in (0, 1):
                for k in V:
                    if k == x or k in C: continue
                    imp([Bp[x, p], N[x, k, p], E[C[1], k], E[C[3], k]], [])
                    for (za, zb) in ((C[1], C[3]), (C[3], C[1])):       # zb joined to the club => za's other P_b-nbrs are a K3 club
                        cond = [Bp[x, p], N[x, k, p], E[zb, k]]
                        for i in V:
                            if i in (x, k) or i in C: continue
                            ci = cond + [N[za, i, p]]
                            m.Add(d0[i, p] == 2).OnlyEnforceIf(ci); m.Add(U[i, p] == 0).OnlyEnforceIf(ci)
                            imp(ci, [E[zb, i].Not()])
                            for i2 in V:
                                if i2 <= i or i2 in (x, k) or i2 in C: continue
                                imp(ci + [N[za, i2, p]], [E[i, i2]])
        if 'swap2' in opts:
            # two-swap minimality (REPORT.md, Lemma S): v active on the cycle, q another cycle vertex, x outside P3 in
            # part p.  If x has <= 1 neighbour in P3 - v - q and q has <= 2 neighbours in P_p - x, exchanging x and q is
            # admissible, so  d_{P3-v-q}(x) - d_p(x) + d_{P_p-x}(q) - d_{P3-v}(q) >= 0.
            for x in V:
                if x in C: continue
                for p in (0, 1):
                    for v in C:
                        for q in C:
                            if q == v: continue
                            adj = 1 if abs(q - v) in (1, L - 1) else 0
                            a = d0[x, 2] - E[x, v] - E[x, q]; b = d0[q, p] - E[x, q]
                            ga = m.NewBoolVar(''); gb = m.NewBoolVar('')
                            m.Add(a >= 2).OnlyEnforceIf(ga); m.Add(b >= 3).OnlyEnforceIf(gb)
                            cc = [ga.Not(), gb.Not(), Bp[x, p]] + ([] if used[x] is True else [used[x]])
                            m.Add(a - d0[x, p] + b - (2 - adj) >= 0).OnlyEnforceIf(cc)
        for i in ([] if TYPEB else range(1, L)):
            x = L + i - 1
            m.Add(Bp[x, 2] == 0); m.Add(E[x, C[i - 1]] == 1); m.Add(E[x, C[(i + 1) % L]] == 1)
            for j in range(L):
                if j not in ((i - 1) % L, i, (i + 1) % L): m.Add(E[x, C[j]] == 0)
            m.Add(d0[x, 2] >= 4).OnlyEnforceIf(E[x, C[i]].Not())
            club(x, [])
        for (c, p), m1 in mem1.items():           # Lemma 4 for the K3 clubs joined to cycle vertices
            for k, lit in m1.items():
                if lit is not None and k not in C: m.Add(d0[k, 2] >= 4).OnlyEnforceIf([eq[c, p], lit, j2(k)])
    if 'l6a' in opts:        # Lemma 6(a) at the base state: c with >= 2 neighbours in the K_r component N_p(c') is joined to it
        for c in C:
            for c2 in C:
                if c == c2: continue
                for p in (0, 1):
                    if R[p] < 3: continue
                    prod = []
                    for k in V:
                        if k in C: continue
                        b = m.NewBoolVar(''); m.AddBoolAnd([N[c2, k, p], E[c, k]]).OnlyEnforceIf(b)
                        m.AddBoolOr([N[c2, k, p].Not(), E[c, k].Not()]).OnlyEnforceIf(b.Not()); prod.append((k, b))
                    two = m.NewBoolVar(''); m.Add(sum(b for _, b in prod) >= 2).OnlyEnforceIf(two)
                    m.Add(sum(b for _, b in prod) <= 1).OnlyEnforceIf(two.Not())
                    for k, b in prod: imp([eq[c2, p], two, N[c2, k, p]], [E[c, k]])
    f6s = 'f6sym' in opts
    if LEVEL >= 2 and not UNSAFE:
        for (c, p), m1 in mem1.items():
            below = (c, p) == (0, 0)
            if not below and 'all2' not in opts: continue
            mv1 = {c: (2, p)}
            for t in V:
                if m1.get(t) is None or (below and t not in T0): continue
                for q in (1 - p, 2):
                    b = eqlit(dS(mv1, t, q), R[q]); cond2 = [eq[c, p], m1[t], b]; mv2 = {c: (2, p), t: (p, q)}
                    S = [k for k in [0] + T0 if k != t] if below else None
                    m2 = state(mv2, t, q, cond2, S=S, f6=below or f6s)
                    if below and LEVEL >= 3:
                        for w in V:
                            if m2.get(w) is None: continue
                            for q2 in P:
                                if q2 == q: continue
                                b3 = eqlit(dS(mv2, w, q2), R[q2])
                                mv3 = dict(mv2); mv3[w] = (q, q2)
                                state(mv3, w, q2, cond2 + [m2[w], b3], f6=f6s)
    if 'hard' not in opts:                         # BFS-prefix pool: a used slot is a named member of a modelled state
        for i in V:
            if used[i] is not True: imp([used[i]], supports[i])
    return m, dict(E=E, Bp=Bp, U=U, M=M, L=L, T0=T0, state=state, eqlit=eqlit, dS=dS, d0=d0, R=R)

def solve(m, X, tl=600, workers=2):
    s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = tl; s.parameters.num_workers = workers
    r = s.Solve(m); name = s.StatusName(r)
    if name not in ('OPTIMAL', 'FEASIBLE'): return name, None
    M = X['M']
    part = [next(p for p in range(3) if s.Value(X['Bp'][i, p])) for i in range(M)]
    edges = [(i, k) for i in range(M) for k in range(i + 1, M) if s.Value(X['E'][i, k])]
    U = [[s.Value(X['U'][i, p]) for p in range(3)] for i in range(M)]
    return 'SAT', dict(part=part, edges=edges, U=U, L=X['L'], T0=X['T0'])

if __name__ == '__main__':
    a = dict(x.split('=') for x in sys.argv[1:])
    R = tuple(int(x) for x in a.get('R', '3,3,2').split(','))
    opts = tuple(a.get('OPTS', '').split(',')) if a.get('OPTS') else ()
    t = time.time()
    m, X = build(M=int(a.get('M', 50)), R=R, DELTA=int(a.get('DELTA', 9)), L=int(a.get('L', 5)), LEVEL=int(a.get('LEVEL', 2)), opts=opts)
    r, w = solve(m, X, tl=float(a.get('TL', 600)))
    print(r, f'{time.time()-t:.0f}s', a, flush=True)
    if w: json.dump(w, open(a.get('OUT', 'static_wit.json'), 'w'))
