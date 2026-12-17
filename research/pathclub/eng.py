"""Small CP-SAT engine for move-sequence windows in the (3,3,2) setting (Delta = 9, omega <= 5).

Independent of window.py except for the catalogue matcher cat.py. Roles are named vertices; distinct roles may be
the same vertex (EQ vars). Unnamed neighbours enter only as counts. Every constraint is a fact proved for real
sequences, so UNSAT is a proof modulo those facts; SAT is only a candidate.

State = dict(active=[(role, part, own)], known=[(members, part)], s3f=[roles] or None,
             endf=[(a, b, interior, roles)], l6=bool)
  own = ('K',)            vertex of an active K4 in a 3-part (the K4 must also be listed in known)
        ('C', None)       vertex of an active odd cycle in P3: exactly 2 neighbours in P3
        ('C', [a, b])     same, and its P3-neighbours are exactly a, b
  known: clique components (exact: no other named vertex of that part is adjacent to a member)
  s3f:   P3-send from this K4 under S3F: every unmoved listed member has exactly 4 nbrs in the other 3-part
  endf:  End Lemma. For listed active K4 vertices w with d_P3(w) = 2: w ~ a iff w ~ b (a, b the two ends of a
         path component at this time; None to skip) and w is not adjacent to any vertex in interior.
  l6:    Lemma 6(b) between the active K4 and every known K3 in the other 3-part.
Transition = ('move', m, frm, to, targets) | ('gap', frozen_roles)
"""
import itertools, sys, time, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ortools.sat.python import cp_model
import networkx as nx, cat

R = {1: 3, 2: 3, 3: 2}; PARTS = (1, 2, 3)

class Model:
    def __init__(self, roles, states, trans, fixed=(), distinct=(), edges=(), nonedges=(), unmoved=(),
                 initial=False, flags=None):
        self.roles = roles; self.ix = {r: i for i, r in enumerate(roles)}; self.n = len(roles)
        assert len(set(roles)) == len(roles)
        self.states, self.trans = states, trans
        assert len(trans) == len(states) - 1
        self.fixed, self.distinct, self.edges, self.nonedges, self.unmoved = fixed, distinct, edges, nonedges, unmoved
        self.initial = initial
        self.flags = dict(lem5a=True, caps=True, s3f=True, endf=True, l6=True, l9=True, K6=True, cat=True)
        if flags: self.flags.update(flags)
        self.cuts = 0

    def build(self):
        M = cp_model.CpModel(); n, S, I = self.n, len(self.states), self.ix; self.M = M
        E, EQ = {}, {}
        for a, b in itertools.combinations(range(n), 2):
            E[a, b] = E[b, a] = M.NewBoolVar(f'e{a}_{b}')
            EQ[a, b] = EQ[b, a] = M.NewBoolVar(f'q{a}_{b}')
            M.AddImplication(EQ[a, b], E[a, b].Not())
        for a, b, c in itertools.permutations(range(n), 3):
            if a < c: M.AddBoolOr([EQ[a, b].Not(), EQ[b, c].Not(), EQ[a, c]])
        rep = []
        for a in range(n):
            r = M.NewBoolVar(f'rep{a}'); prev = [EQ[b, a] for b in range(a)]
            if prev:
                M.AddBoolOr(prev + [r])
                for x in prev: M.AddImplication(x, r.Not())
            else: M.Add(r == 1)
            rep.append(r)
        self.E, self.EQ, self.rep = E, EQ, rep
        for x, y in self.distinct: M.Add(EQ[I[x], I[y]] == 0)
        for x, y in self.edges: M.Add(E[I[x], I[y]] == 1)
        for x, y in self.nonedges: M.Add(E[I[x], I[y]] == 0)
        P = {}
        for a in range(n):
            for s in range(S):
                vs = [M.NewBoolVar(f'p{a}_{s}_{i}') for i in PARTS]; M.AddExactlyOne(vs)
                for i, v in zip(PARTS, vs): P[a, s, i] = v
        self.P = P
        for (r, s, i) in self.fixed: M.Add(P[I[r], s, i] == 1)
        for a, b in itertools.combinations(range(n), 2):
            q = EQ[a, b]
            for t in range(n):
                if t not in (a, b): M.Add(E[a, t] == E[b, t]).OnlyEnforceIf(q)
            for s in range(S):
                for i in PARTS: M.Add(P[a, s, i] == P[b, s, i]).OnlyEnforceIf(q)
        cache = {}
        def AND(x, y):
            k = (x.Index(), y.Index()) if x.Index() < y.Index() else (y.Index(), x.Index())
            if k not in cache:
                v = M.NewBoolVar(''); M.AddBoolAnd([x, y]).OnlyEnforceIf(v); M.AddBoolOr([x.Not(), y.Not(), v]); cache[k] = v
            return cache[k]
        nr = {(a, t): AND(E[a, t], rep[t]) for a in range(n) for t in range(n) if a != t}
        deg = [M.NewIntVar(8, 9, f'deg{a}') for a in range(n)]
        U = []
        for a in range(n):
            u = M.NewIntVar(0, 9, f'U{a}'); M.Add(u == deg[a] - sum(nr[a, t] for t in range(n) if t != a)); U.append(u)
        for a, b in itertools.combinations(range(n), 2): M.Add(deg[a] == deg[b]).OnlyEnforceIf(EQ[a, b])
        # move bookkeeping. Old rule: each vertex changes part at most once (including before the window).
        # Relaxed rule (flag relaxed): a vertex may move if it has never moved, or if it has moved exactly once,
        # that move was into P3, and it now leaves P3. So at most two moves, the second one out of P3.
        RX = self.flags.get('relaxed', False)
        ch = {}
        for a in range(n):
            for s in range(S - 1):
                c = M.NewBoolVar(f'ch{a}_{s}')
                same = [AND(P[a, s, i], P[a, s + 1, i]) for i in PARTS]
                M.Add(sum(same) == 1).OnlyEnforceIf(c.Not()); M.Add(sum(same) == 0).OnlyEnforceIf(c)
                ch[a, s] = c
        mvb = [M.NewBoolVar(f'mvb{a}') for a in range(n)]          # moved at least once before the window
        mvb2 = [M.NewBoolVar(f'mvbb{a}') for a in range(n)]        # moved twice before the window
        for a in range(n):
            M.AddImplication(mvb2[a], mvb[a])
            if not RX: M.Add(mvb2[a] == 0)
            M.Add(mvb[a] + mvb2[a] + sum(ch[a, s] for s in range(S - 1)) <= (2 if RX else 1))
        for a, b in itertools.combinations(range(n), 2):
            M.Add(mvb[a] == mvb[b]).OnlyEnforceIf(EQ[a, b]); M.Add(mvb2[a] == mvb2[b]).OnlyEnforceIf(EQ[a, b])
        unm = {}
        for a in range(n):
            for s in range(S):
                u = M.NewBoolVar(f'unm{a}_{s}'); lits = [mvb[a]] + [ch[a, x] for x in range(s)]
                for l in lits: M.AddImplication(l, u.Not())
                M.AddBoolOr(lits + [u]); unm[a, s] = u
        if RX:
            for a in range(n):
                M.AddImplication(mvb2[a], P[a, 0, 3].Not())
                for s in range(S - 1): M.AddBoolOr([ch[a, s].Not(), unm[a, s], P[a, s, 3]])   # a second move starts in P3
                # a vertex that left P3 by its first move never moves again: covered, since it is then moved and not in P3
        self.ch, self.mvb, self.unm = ch, mvb, unm
        for r in self.unmoved: M.Add(mvb[I[r]] == 0)
        if self.initial:
            for a in range(n): M.Add(mvb[a] == 0)
        def cnt(w, s, i, pred=None):
            ts = []
            for t in range(n):
                if t == w: continue
                v = AND(nr[w, t], P[t, s, i])
                if pred is not None: v = AND(v, pred[t])
                ts.append(v)
            return sum(ts)
        def member(t, mem):   # literals: t is one of mem (None = certainly)
            idx = [I[r] for r in mem]
            return None if t in idx else [EQ[t, k] for k in idx]
        F = self.flags; US = {}
        USany = {}
        def usof(a, st_):
            if (a, st_) in US: return US[a, st_]
            if (a, st_) not in USany:
                u = {i: M.NewIntVar(0, 9, '') for i in PARTS}; M.Add(sum(u.values()) == U[a]); USany[a, st_] = u
            return USany[a, st_]
        def dg(a, st_, i): return cnt(a, st_, i) + usof(a, st_)[i]
        for s, st in enumerate(self.states):
            # known clique components
            for (mem, kp) in st.get('known', []):
                idx = [I[r] for r in mem]
                for a in idx: M.Add(P[a, s, kp] == 1)
                for a, b in itertools.combinations(idx, 2): M.Add(E[a, b] == 1)
                for t in range(n):
                    if t in idx: continue
                    ml = [EQ[t, k] for k in idx]
                    for a in idx: M.AddBoolOr(ml + [P[t, s, kp].Not(), E[a, t].Not()])
            for (r, p, own) in st['active']:
                w = I[r]; M.Add(P[w, s, p] == 1)
                us = {i: M.NewIntVar(0, 9, '') for i in PARTS}; M.Add(sum(us.values()) == U[w]); US[w, s] = us
                if own[0] == 'K': M.Add(us[p] == 0)
                else:
                    M.Add(cnt(w, s, 3) + us[3] == 2)
                    if own[1] is not None:
                        M.Add(us[3] == 0)
                        for c in own[1]: M.Add(E[w, I[c]] == 1); M.Add(P[I[c], s, 3] == 1)
                        for t in range(n):
                            if t == w: continue
                            ml = member(t, own[1])
                            if ml is not None: M.AddBoolOr(ml + [P[t, s, 3].Not(), E[w, t].Not()])
                if own[0] == 'K' and F.get('endgen', True):
                    # End Lemma for every active K4 vertex with exactly 2 neighbours in P3: both are ends of a
                    # path component, so each has at most one other neighbour in P3.
                    e2 = M.NewBoolVar(''); d3 = cnt(w, s, 3) + us[3]
                    M.Add(d3 == 2).OnlyEnforceIf(e2); M.Add(d3 != 2).OnlyEnforceIf(e2.Not())
                    for y in range(n):
                        if y == w: continue
                        ny = AND(E[w, y], P[y, s, 3])
                        M.Add(sum(AND(nr[y, t], P[t, s, 3]) for t in range(n) if t not in (y, w)) <= 1).OnlyEnforceIf([e2, ny])
                        if F.get('hyp', True):
                            # the partition after moving w into P3 is minimum with y on its active odd cycle
                            c = [e2, ny]; o = 3 - p
                            M.Add(dg(y, s, 3) == 1).OnlyEnforceIf(c)
                            M.Add(dg(y, s, p) >= 4).OnlyEnforceIf(c); M.Add(dg(y, s, p) <= 5).OnlyEnforceIf(c)
                            M.Add(dg(y, s, o) >= 3).OnlyEnforceIf(c); M.Add(dg(y, s, o) <= 4).OnlyEnforceIf(c)
                for i in PARTS:
                    if i == p: continue
                    M.Add(cnt(w, s, i) + us[i] >= R[i])
                    if F['caps']: M.Add(cnt(w, s, i) + us[i] <= R[i] + 1)
                    if F.get('l42', True) and i != 3 and (F.get('l42s') is None or s in F['l42s']):
                        # Lemma 4(2) for every active vertex, not only the mover: if w has exactly r_i = 3
                        # neighbours in P_i, they are a K3 component of G[P_i] (so G[P_i + w] has a K4 component).
                        b3 = M.NewBoolVar(''); di = cnt(w, s, i) + us[i]
                        M.Add(di == 3).OnlyEnforceIf(b3); M.Add(di != 3).OnlyEnforceIf(b3.Not())
                        nb = {y: AND(E[w, y], P[y, s, i]) for y in range(n) if y != w}
                        if r in st.get('dead_exits', ()):
                            # stuck under the relaxed rule with the LIVE policy: every club this vertex could exit
                            # into is dead, i.e. the K3 it is joined to has no never-moved vertex
                            for y in range(n):
                                if y != w: M.AddBoolOr([b3.Not(), E[w, y].Not(), P[y, s, i].Not(), unm[y, s].Not()])
                        if F.get('hyp', True):
                            # the partition after moving w into P_i is minimum with active K4 = w + its 3 neighbours
                            b_ = 6 - i - p
                            for y in nb:
                                c = [b3, nb[y]]
                                M.Add(dg(y, s, i) == 2).OnlyEnforceIf(c)
                                M.Add(dg(y, s, p) >= R[p] + 1).OnlyEnforceIf(c); M.Add(dg(y, s, p) <= R[p] + 2).OnlyEnforceIf(c)
                                M.Add(dg(y, s, b_) >= R[b_]).OnlyEnforceIf(c); M.Add(dg(y, s, b_) <= R[b_] + 1).OnlyEnforceIf(c)
                        for y in nb:
                            for t in nb:
                                if t == y: continue
                                # y a neighbour of w in P_i, t in P_i adjacent to y  =>  t adjacent to w
                                M.AddBoolOr([b3.Not(), nb[y].Not(), E[y, t].Not(), P[t, s, i].Not(), E[w, t]])
                                # two distinct neighbours of w in P_i are adjacent
                                if y < t: M.AddBoolOr([b3.Not(), nb[y].Not(), nb[t].Not(), EQ[y, t], E[y, t]])
                    if F['lem5a'] and i != 3:
                        ks = [mem for (mem, kp) in st.get('known', []) if kp == i]
                        out = {}
                        for t in range(n):
                            lits = []; sure = False
                            for mem in ks:
                                ml = member(t, mem)
                                if ml is None: sure = True
                                else: lits += ml
                            v = M.NewBoolVar('')     # t lies in no known component of part i
                            if sure: M.Add(v == 0)
                            elif lits:
                                for l in lits: M.AddImplication(l, v.Not())
                                M.AddBoolOr(lits + [v])
                            else: M.Add(v == 1)
                            out[t] = v
                        opts = [M.NewBoolVar('')]
                        M.Add(cnt(w, s, i, pred=out) + us[i] >= 3).OnlyEnforceIf(opts[0])
                        for mem in ks:
                            if len(mem) != 3: continue
                            o = M.NewBoolVar(''); opts.append(o)
                            for k in mem:
                                if I[k] == w: M.Add(o == 0)
                                else: M.AddImplication(o, E[w, I[k]])
                        M.AddBoolOr(opts)
            # club-path integrity: P3-neighbourhood of a named, non-active path vertex whose position is known
            for (r, allowed, maxc, need_unm) in st.get('p3sub', []):
                a = I[r]; M.Add(P[a, s, 3] == 1); lits = []
                for t in range(n):
                    if t == a: continue
                    v = AND(nr[a, t], P[t, s, 3]); lits.append(v)
                    if allowed is not None:
                        ml = member(t, allowed)
                        if ml is not None: M.AddBoolOr(ml + [P[t, s, 3].Not(), E[a, t].Not()])
                    if need_unm: M.AddBoolOr([P[t, s, 3].Not(), E[a, t].Not(), unm[t, s]])
                if maxc is not None: M.Add(sum(lits) <= maxc)
            act = {I[r]: p for (r, p, own) in st['active']}
            if F.get('slot'):
                # Slot Lemma (research/swap/README.md): x about to re-enter the slot that y left (first re-entry of the
                # leftover path), partition also c-minimal. Then x ~ y or y has >= 2 new P3-neighbours (d_P3(y) >= 4).
                for (xr, yr) in st.get('slot', []):
                    g = M.NewBoolVar(''); M.Add(dg(I[yr], s, 3) >= 4).OnlyEnforceIf(g)
                    M.AddBoolOr([E[I[xr], I[yr]], g])
            if F.get('f6'):
                # single-vertex minimality (research/static/README.md, F6), v any vertex of the active component
                RR = {1: 3, 2: 3, 3: 2}
                for v, pv in act.items():
                    for y in range(n):
                        if y == v: continue
                        for pa in PARTS:
                            own = dg(y, s, pa) - (E[y, v] if pa == pv else 0)
                            for pb in PARTS:
                                if pb == pa: continue
                                db = dg(y, s, pb) - (E[y, v] if pb == pv else 0)
                                g1 = M.NewBoolVar(''); g2 = M.NewBoolVar('')
                                M.Add(db >= RR[pb]).OnlyEnforceIf(g1); M.Add(db >= own).OnlyEnforceIf(g2)
                                M.AddBoolOr([P[y, s, pa].Not(), EQ[y, v], g1, g2])
            if F['s3f'] and st.get('s3f'):
                for r in st['s3f']:
                    w = I[r]; o = 3 - act[w]
                    M.Add(cnt(w, s, o) + US[w, s][o] == 4).OnlyEnforceIf(unm[w, s])
            if F['endf']:
                for (a, b, interior, rs) in st.get('endf', []):
                    for r in rs:
                        w = I[r]; b2 = M.NewBoolVar('')
                        d3 = cnt(w, s, 3) + US[w, s][3]
                        M.Add(d3 == 2).OnlyEnforceIf(b2); M.Add(d3 != 2).OnlyEnforceIf(b2.Not())
                        if a is not None: M.Add(E[w, I[a]] == E[w, I[b]]).OnlyEnforceIf(b2)
                        for x in interior: M.AddImplication(b2, E[w, I[x]].Not())
                        if F.get('rot') and a is not None:
                            # Rotation Lemma (research/pathclub/analysis/ROTATION.md): w unmoved in the active K4 (so
                            # w != v when the K4 has a moved member), w's P3-neighbours exactly the ends a, b of a path
                            # component C of P3. Then every y in C has d_other(y) >= 3 and d_own(y) - [y ~ w] >= 3.
                            K4r = [I[q] for q in rs]
                            hasmv = M.NewBoolVar('')
                            M.AddBoolOr([unm[k, s].Not() for k in K4r]).OnlyEnforceIf(hasmv)
                            cond = [b2, E[w, I[a]], E[w, I[b]], EQ[I[a], I[b]].Not(), unm[w, s], hasmv]
                            pw = act[w]; po = 3 - pw
                            for c in [a, b] + list(interior):
                                y = I[c]
                                M.Add(dg(y, s, po) >= 3).OnlyEnforceIf(cond)
                                M.Add(dg(y, s, pw) - E[y, w] >= 3).OnlyEnforceIf(cond)
                        if F.get('swap') and a is not None:
                            # Two-for-one swap (research/swap/README.md, after Rabern's destroy lemma): w in the active K4
                            # with exactly two P3-neighbours, z one of them, y any vertex outside P3. If
                            # q = d_{P3-z}(y) + [w~y] <= 1 then (y, w -> P3; z active) is a valid partition, so
                            # d_own-w(y) + d_P3(z) <= 1 + q.
                            for zr in (a, b):
                                z = I[zr]; d3z = dg(z, s, 3)
                                for y in range(n):
                                    if y in (w, z): continue
                                    q = dg(y, s, 3) - E[y, z] + E[w, y]
                                    g = M.NewBoolVar(''); M.Add(q >= 2).OnlyEnforceIf(g)
                                    for pa in (1, 2):
                                        own = dg(y, s, pa) - (E[y, w] if pa == act[w] else 0)
                                        M.Add(own + d3z <= 1 + q).OnlyEnforceIf([g.Not(), b2, E[w, z], P[z, s, 3], P[y, s, pa], EQ[y, w].Not()])
            K4 = [I[r] for (r, p, own) in st['active'] if own[0] == 'K']
            if K4:
                p = act[K4[0]]
                if F['l9'] and not st.get('no_l9'): M.AddBoolOr([unm[a, s] for a in K4])
                if F.get('l6s', True) and st.get('l6'):
                    # Lemma 6 with a K2 club of P3 (K2 write-up, 6-S): if {y1, y2} is a K2 component of P3, u in the
                    # active K4 is adjacent to both, and v in {y1, y2} has >= 2 neighbours in K4 - u, then v ~ all of K4.
                    for y1, y2 in itertools.combinations(range(n), 2):
                        if y1 in K4 or y2 in K4: continue
                        k2 = M.NewBoolVar('')
                        conds = [E[y1, y2], P[y1, s, 3], P[y2, s, 3]]
                        one1 = M.NewBoolVar(''); one2 = M.NewBoolVar('')
                        M.Add(dg(y1, s, 3) == 1).OnlyEnforceIf(one1); M.Add(dg(y1, s, 3) != 1).OnlyEnforceIf(one1.Not())
                        M.Add(dg(y2, s, 3) == 1).OnlyEnforceIf(one2); M.Add(dg(y2, s, 3) != 1).OnlyEnforceIf(one2.Not())
                        conds += [one1, one2]
                        M.AddBoolAnd(conds).OnlyEnforceIf(k2); M.AddBoolOr([c.Not() for c in conds] + [k2])
                        for u_ in K4:
                            both = [k2, E[u_, y1], E[u_, y2]]
                            for v_ in (y1, y2):
                                c2 = sum(E[v_, x] for x in K4 if x != u_); tw = M.NewBoolVar('')
                                M.Add(c2 >= 2).OnlyEnforceIf(tw); M.Add(c2 <= 1).OnlyEnforceIf(tw.Not())
                                for x in K4: M.AddBoolOr([b.Not() for b in both] + [tw.Not(), E[v_, x]])
                if F['l6'] and st.get('l6'):
                    for (mem, kp) in st.get('known', []):
                        if kp != 3 - p or len(mem) != 3: continue
                        Sc = [I[r] for r in mem]
                        for w in K4:
                            two = M.NewBoolVar(''); c = sum(E[w, v] for v in Sc)
                            M.Add(c >= 2).OnlyEnforceIf(two); M.Add(c <= 1).OnlyEnforceIf(two.Not())
                            for v in Sc:
                                c2 = sum(E[v, x] for x in K4 if x != w); tw = M.NewBoolVar('')
                                M.Add(c2 >= 2).OnlyEnforceIf(tw); M.Add(c2 <= 1).OnlyEnforceIf(tw.Not())
                                for x in K4: M.AddBoolOr([two.Not(), tw.Not(), E[v, x]])
        # Arrivals stay in full clubs: a vertex that has moved and sits in a 3-part lies in a K3 component whenever its
        # club is not the active one (K4 when it is). A moved vertex in P3 lies on a path or cycle.
        if F.get('club2', True):
            for s, st in enumerate(self.states):
                actK = [I[r] for (r, p, own) in st['active'] if own[0] == 'K']
                if F.get('club2_states') is not None and s not in F['club2_states']: continue
                for a in range(n):
                    if a in actK: continue
                    if F.get('club2_roles') is not None and self.roles[a] not in F['club2_roles']: continue
                    notact = [EQ[a, k].Not() for k in actK]
                    mv = unm[a, s].Not()
                    for i in ((1, 2) if F.get('club2_3part', True) else ()):
                        c = [mv, P[a, s, i]] + notact
                        M.Add(dg(a, s, i) == 2).OnlyEnforceIf(c)
                        nb = {y: AND(E[a, y], P[y, s, i]) for y in range(n) if y != a}
                        for y in nb:
                            for t in nb:
                                if t == y: continue
                                M.AddBoolOr([x.Not() for x in c] + [nb[y].Not(), E[y, t].Not(), P[t, s, i].Not(), E[a, t], EQ[a, t]])
                                if y < t: M.AddBoolOr([x.Not() for x in c] + [nb[y].Not(), nb[t].Not(), EQ[y, t], E[y, t]])
                    c3 = [mv, P[a, s, 3]]
                    if F.get('club2_p3', True):
                        M.Add(dg(a, s, 3) <= 2).OnlyEnforceIf(c3); M.Add(dg(a, s, 3) >= 1).OnlyEnforceIf(c3)
        for s, t in enumerate(self.trans):
            if t[0] == 'gap':
                for r in t[1]: M.Add(ch[I[r], s] == 0)
                continue
            _, m, frm, to, tg = t; m_ = I[m]
            M.Add(P[m_, s, frm] == 1); M.Add(P[m_, s + 1, to] == 1)
            if RX and frm != 3: M.Add(unm[m_, s] == 1)      # only never-moved vertices leave a K4
            M.Add(US[m_, s][to] == 0)
            for c in tg: M.Add(E[m_, I[c]] == 1); M.Add(P[I[c], s, to] == 1)
            for x in range(n):
                if x == m_: continue
                ml = member(x, tg)
                if ml is not None: M.AddBoolOr(ml + [P[x, s, to].Not(), E[m_, x].Not()])
                for i in PARTS: M.Add(P[x, s, i] == P[x, s + 1, i]).OnlyEnforceIf(EQ[x, m_].Not())
        self.deg = deg

    def solve(self, tlimit=300, workers=2):
        t0 = time.time(); self.build(); I = self.ix
        while True:
            left = tlimit - (time.time() - t0)
            if left <= 0: return 'TIMEOUT', None
            sv = cp_model.CpSolver(); sv.parameters.num_workers = workers; sv.parameters.max_time_in_seconds = left
            st = sv.Solve(self.M)
            if st == cp_model.INFEASIBLE: return 'UNSAT', None
            if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE): return 'TIMEOUT', None
            reps = [a for a in range(self.n) if sv.Value(self.rep[a])]
            G = nx.Graph(); G.add_nodes_from(reps)
            G.add_edges_from((a, b) for a, b in itertools.combinations(reps, 2) if sv.Value(self.E[a, b]))
            bad = []
            if self.flags['K6']: bad = [sorted(k[:6]) for k in nx.find_cliques(G) if len(k) >= 6]
            if not bad and self.flags['cat']: bad = [sorted(f) for f in cat.find_all(G, limit=40)]
            if bad:
                for sub in bad:
                    lits = [self.EQ[a, b] for a, b in itertools.combinations(sub, 2)]
                    lits += [self.E[a, b].Not() if G.has_edge(a, b) else self.E[a, b] for a, b in itertools.combinations(sub, 2)]
                    self.M.AddBoolOr(lits); self.cuts += 1
                continue
            cls = {}
            for a in range(self.n):
                r = min([a] + [b for b in range(a) if sv.Value(self.EQ[b, a])]); cls.setdefault(r, []).append(self.roles[a])
            name = {r: '='.join(v) for r, v in cls.items()}
            return 'SAT', dict(classes=list(cls.values()),
                               edges=sorted((name[a], name[b]) for a, b in G.edges()),
                               parts={name[r]: ''.join(str(next(i for i in PARTS if sv.Value(self.P[r, s, i])))
                                                       for s in range(len(self.states))) for r in reps},
                               deg={name[r]: sv.Value(self.deg[r]) for r in reps})
