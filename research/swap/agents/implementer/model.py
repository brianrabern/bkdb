#!/usr/bin/env python3
"""
Stage 2/3: a constraint model (OR-tools CP-SAT) for one club-local case.

Vertices
  roles: a, b, e1, e2, e3, g1, g2, w1, (w2), s1, s2, s3, merged according to the case's coincidences;
  pool:  up to 6 optional anonymous vertices c1..c6 (distinct from the roles and from each other),
         present only as members of the K4 that a joins (KA) or that b joins (KB);
  everything else: per named vertex, counts of unnamed neighbours by "trajectory" (see below).

Times (placements of all vertices; the uncoloured vertex is placed in the part of its active component)
  t0 = K1   sending K4 of e1          t1 = T1 triangle e1 a b      t2 = KA  (a has joined its K4)
  t3 = K2   sending K4 of e2          t4 = T2 triangle e1 e2 b     t5 = KB  (b has joined its K4)
  t6 = K3   sending K4 of e3          t7 = T3 triangle e1 e2 e3
  Epochs E1 = {t0,t1,t2}, E2 = {t3,t4,t5}, E3 = {t6,t7}.  Inside an epoch the partitions are consecutive,
  so the only vertices that change part are e_i (K_i -> T_i) and a, b (T -> KA/KB).  Between epochs
  ("gaps") anything may move, once.

Unnamed neighbours (soundness): for every named vertex v and every trajectory tau = (p1,p2,p3) with at most
  one change, an integer c[v,tau] >= 0 counts the neighbours of v that are not named vertices and whose parts in
  the three epochs are p1,p2,p3.  Every real vertex moves at most once and not inside an epoch (unless named),
  so a real configuration always yields such counts; nothing else is assumed about unnamed vertices.

Every constraint is tagged with the fact it instantiates; see REPORT.md section (b).
"""
import itertools, time, json, sys, warnings
warnings.filterwarnings("ignore", category=SyntaxWarning)
from ortools.sat.python import cp_model

PARTS = (0, 1, 3)
EPOCH = [0, 0, 0, 1, 1, 1, 2, 2]
KSTATES = (0, 3, 6)
TSTATES = (1, 4, 7)


class Case:
    def __init__(self, d):
        self.pattern, self.j = d['pattern'], d['j']
        self.alpha, self.beta = d['a_to'], d['b_to']
        self.co = [tuple(x) for x in d['co']]
        self.id = d.get('id', '?')

    def __repr__(self):
        return '%s j=%d a->%d b->%d %s' % (self.pattern, self.j, self.alpha, self.beta,
                                           ' '.join('%s=%s' % c for c in self.co) or '-')


class K2Model:
    def __init__(self, case, opts=None):
        self.case = case
        self.o = dict(pool=6, poolL=0, poolH=0, poolN=0, name_e=(), lam=True, k6=True, exch=False, f6=True, c1=True, l6a=True, l4=True,
                      clubs=True, s3f=True, d4=True, excl=True, vm=False, cons12=None, cons56=None, lineage=True, control2=False)
        if opts:
            self.o.update(opts)
        self.m = cp_model.CpModel()
        self._and_cache = {}
        self.EP = list(EPOCH)
        self.TMAX = 6 if self.o['control2'] else 8
        self.KS = [t for t in KSTATES if t < self.TMAX]
        self.TS = [t for t in TSTATES if t < self.TMAX]
        self.build()

    # ------------------------------------------------------------------ helpers
    def lit_and(self, a, b):
        """literal for (a and b); a, b are BoolVars or python 0/1."""
        if a is 0 or b is 0 or a is False or b is False:
            return 0
        if a is 1 or a is True:
            return b
        if b is 1 or b is True:
            return a
        key = (a.Index(), b.Index()) if a.Index() <= b.Index() else (b.Index(), a.Index())
        if key in self._and_cache:
            return self._and_cache[key]
        if a.Index() == b.Index():
            return a
        x = self.m.NewBoolVar('')
        self.m.AddBoolAnd([a, b]).OnlyEnforceIf(x)
        self.m.AddBoolOr([a.Not(), b.Not(), x])
        self._and_cache[key] = x
        return x

    def neg(self, a):
        if a is 0 or a is False:
            return 1
        if a is 1 or a is True:
            return 0
        return a.Not()

    def imp(self, conds, concl):
        """conds (list of lits/consts) => concl (lit/const)."""
        cs = []
        for c in conds:
            if c is 0 or c is False:
                return
            if c is 1 or c is True:
                continue
            cs.append(c)
        if concl is 1 or concl is True:
            return
        if concl is 0 or concl is False:
            if not cs:
                self.m.AddBoolOr([self.FALSE])
            else:
                self.m.AddBoolOr([c.Not() for c in cs])
            return
        self.m.AddBoolOr([c.Not() for c in cs] + [concl])

    def lin_if(self, ct_fn, conds):
        """add linear constraint (built by ct_fn()) enforced if all conds hold."""
        cs = []
        for c in conds:
            if c is 0 or c is False:
                return
            if c is 1 or c is True:
                continue
            cs.append(c)
        ct = ct_fn()
        if cs:
            ct.OnlyEnforceIf(cs)

    # ------------------------------------------------------------------ build
    def build(self):
        m, case, o = self.m, self.case, self.o
        self.FALSE = m.NewBoolVar('FALSE')
        m.Add(self.FALSE == 0)
        pat, j, al, be = case.pattern, case.j, case.alpha, case.beta
        pR, pS = (0, 1) if pat in ('I', 'II') else (1, 0)
        self.pR, self.pS = pR, pS

        # ---- roles and coincidences -------------------------------------------------
        rroles = ['g1', 'g2', 'w1'] + (['w2'] if j == 2 else [])
        sroles = ['s1', 's2', 's3']
        allroles = ['a', 'b', 'e1', 'e2', 'e3'] + rroles + sroles
        rep = {r: r for r in allroles}
        free_s = list(sroles)
        for r, v in case.co:
            if v in ('a', 'b'):
                rep[r] = v
            elif v == 'S':
                s = free_s.pop(0)
                rep[s] = rep[r] if r in ('a', 'b') else r
        self.rep = rep
        names = []
        for r in allroles:
            if rep[r] not in names:
                names.append(rep[r])
        npool = o['pool']
        poolA = ['c%d' % i for i in range(1, npool + 1)]          # members of KA / KB
        poolL = ['x%d' % i for i in range(1, o['poolL'] + 1)]     # later arrivals at the clubs of a and b
        poolH = ['h%d' % i for i in range(1, o['poolH'] + 1)]     # departed originals of R (at m1) and S
        poolN = ['n%d' % i for i in range(1, o['poolN'] + 1)]     # other neighbours of the entrants (generic)
        pool = poolA + poolL + poolH + poolN
        self.pool, self.poolA, self.poolL, self.poolH, self.poolN = pool, poolA, poolL, poolH, poolN
        V = names + pool
        self.V, self.idx = V, {v: i for i, v in enumerate(V)}
        n = len(V)
        rolesof = {v: [r for r in allroles if rep[r] == v] for v in names}
        self.rolesof = rolesof
        R = lambda r: rep[r]

        # which entrant comes from which club / which K-state is which
        if pat == 'I':
            Rent, Sent = ('e1', 'e2'), 'e3'
            tm1, tm2, tms = 0, 3, 6
        elif pat == 'II':
            Rent, Sent = ('e1', 'e3'), 'e2'
            tm1, tm2, tms = 0, 6, 3
        else:
            Rent, Sent = ('e2', 'e3'), 'e1'
            tm1, tm2, tms = 3, 6, 0
        self.tm1, self.tm2, self.tms = tm1, tm2, tms
        Rm1 = [Rent[0], Rent[1], R('g1'), R('g2')]
        Rm2 = [Rent[1], R('g1'), R('g2'), R('w1')] if j == 1 else [Rent[1], R('g1'), R('w1'), R('w2')]
        Sms = [Sent, R('s1'), R('s2'), R('s3')]
        K4 = {tm1: Rm1, tm2: Rm2, tms: Sms}
        K4part = {tm1: pR, tm2: pR, tms: pS}
        self.K4, self.K4part = K4, K4part
        assert all(len(set(k)) == 4 for k in K4.values()), (case, K4)
        TRI = {1: ['e1', 'a', 'b'], 4: ['e1', 'e2', 'b'], 7: ['e1', 'e2', 'e3']}
        ZK2 = {0: ('a', 'b'), 2: ('e1', 'b'), 3: ('e1', 'b'), 5: ('e1', 'e2'), 6: ('e1', 'e2')}
        self.TRI, self.ZK2 = TRI, ZK2
        eorig = {'e1': 0}
        for e in Rent:
            eorig[e] = pR
        eorig[Sent] = pS
        assert eorig['e1'] == 0

        # ---- consecutive variants ----------------------------------------------------
        # cons12: KA (t2) and K2 (t3) are the same partition; cons56: KB (t5) and K3 (t6).
        def arrival_role(t):
            if t == tm1:
                return R('g1')
            if t == tm2:
                return R('w1') if j == 1 else R('w2')
            return None
        c12 = c56 = 0
        if arrival_role(3) == 'a':
            c12 = 1
        if arrival_role(6) == 'b':
            c56 = 1
        # a (b) is a role of S and S sends next: the solver decides (unless forced by opts)
        a_in_next_S = (tms == 3 and 'a' in Sms)
        b_in_next_S = (tms == 6 and 'b' in Sms)
        if a_in_next_S:
            c12 = m.NewBoolVar('cons12') if o['cons12'] is None else int(o['cons12'])
        if b_in_next_S:
            c56 = m.NewBoolVar('cons56') if o['cons56'] is None else int(o['cons56'])
        self.c12, self.c56 = c12, c56

        # ---- placements ----------------------------------------------------------------
        # inp[v][t][p] literal; mv[v][t] literal "v has made its move before the partition t"
        inp = {v: [None] * 8 for v in V}
        mv = {v: [None] * 8 for v in V}
        present = {v: 1 for v in V}
        self.floats = {}

        def const_place(v, parts, moved):
            for t in range(8):
                inp[v][t] = {p: (1 if parts[t] == p else 0) for p in PARTS}
                mv[v][t] = moved[t]

        for e, tk in (('e1', 0), ('e2', 3), ('e3', 6)):
            const_place(e, [eorig[e] if t <= tk else 3 for t in range(8)], [0 if t <= tk else 1 for t in range(8)])
        const_place('a', [3, 3] + [al] * 6, [0, 0] + [1] * 6)
        const_place('b', [3] * 5 + [be] * 3, [0] * 5 + [1] * 3)

        for v in V:
            if v in ('a', 'b', 'e1', 'e2', 'e3'):
                continue
            ispool = v in pool
            pe = []
            for E in range(3):
                d = {p: m.NewBoolVar('%s_E%d_%d' % (v, E, p)) for p in PARTS}
                pe.append(d)
            if ispool:
                pr = m.NewBoolVar('present_' + v)
                present[v] = pr
                for E in range(3):
                    m.Add(sum(pe[E].values()) == 1).OnlyEnforceIf(pr)
                    m.Add(sum(pe[E].values()) == 0).OnlyEnforceIf(pr.Not())
            else:
                for E in range(3):
                    m.AddExactlyOne(list(pe[E].values()))
            m0 = m.NewBoolVar('%s_m0' % v)
            ch12 = m.NewBoolVar('%s_ch12' % v)
            ch23 = m.NewBoolVar('%s_ch23' % v)
            for p in PARTS:
                # same part in consecutive epochs unless changed
                m.AddBoolOr([pe[0][p].Not(), pe[1][p], ch12])
                m.AddBoolOr([pe[0][p].Not(), pe[1][p].Not(), ch12.Not()])
                m.AddBoolOr([pe[1][p].Not(), pe[2][p], ch23])
                m.AddBoolOr([pe[1][p].Not(), pe[2][p].Not(), ch23.Not()])
            if ispool:
                m.AddImplication(present[v].Not(), ch12.Not())
                m.AddImplication(present[v].Not(), ch23.Not())
                m.AddImplication(present[v].Not(), m0.Not())
            # [once] every vertex moves at most once
            m.AddBoolOr([ch12.Not(), ch23.Not()])
            m.AddImplication(m0, ch12.Not())
            m.AddImplication(m0, ch23.Not())
            mvE2 = m.NewBoolVar('')
            m.AddBoolOr([m0, ch12]).OnlyEnforceIf(mvE2)
            m.AddImplication(m0, mvE2)
            m.AddImplication(ch12, mvE2)
            mvE3 = m.NewBoolVar('')
            m.AddBoolOr([mvE2, ch23]).OnlyEnforceIf(mvE3)
            m.AddImplication(mvE2, mvE3)
            m.AddImplication(ch23, mvE3)
            for t in range(8):
                inp[v][t] = pe[EPOCH[t]]
                mv[v][t] = (m0, mvE2, mvE3)[EPOCH[t]]
            self.floats[v] = dict(pe=pe, m0=m0, ch12=ch12, ch23=ch23)
            # consecutive variants: no vertex moves in the gap
            if c12 is not 0:
                self.imp([c12], ch12.Not())
            if c56 is not 0:
                self.imp([c56], ch23.Not())
        self.inp, self.mv, self.present = inp, mv, present
        # club[v]: v is known to lie in a clique component whenever it is in a 3-part, and in a path/cycle
        # component whenever it is in P3 (it is, was or will be in an active component).
        club = {}
        for v in V:
            if v in poolN:
                f = self.floats[v]
                cl = m.NewBoolVar('club_' + v)
                m.AddBoolOr([f['m0'], f['ch12'], f['ch23']]).OnlyEnforceIf(cl)
                for l in (f['m0'], f['ch12'], f['ch23']):
                    m.AddImplication(l, cl)
                club[v] = cl
            else:
                club[v] = present[v]
        self.club = club

        def fix(v, E, p, neq=False):
            """float v is (not) in part p in epoch E"""
            f = self.floats[v]
            m.Add(f['pe'][E][p] == (0 if neq else 1))

        F = self.floats
        # ---- role constraints on floats ------------------------------------------------
        # R roles
        def is_float(r):
            return R(r) in F
        g1, g2, w1 = R('g1'), R('g2'), R('w1')
        w2 = R('w2') if j == 2 else None
        if is_float('g1'):
            if pat in ('I', 'II'):
                for E in range(3):
                    fix(g1, E, pR)
                m.Add(F[g1]['m0'] == 1)            # g1 is the arrival at m1 = t0
            else:
                fix(g1, 1, pR); fix(g1, 2, pR)
                fix(g1, 0, pR, neq=True)           # arrives at the end of gap 1 (it makes R active at t3)
                m.Add(F[g1]['m0'] == 0)
        if is_float('g2'):
            if j == 1:
                if pat in ('I', 'II'):
                    for E in range(3):
                        fix(g2, E, pR)
                else:
                    fix(g2, 1, pR); fix(g2, 2, pR)
            else:
                m.Add(F[g2]['m0'] == 0)            # j = 2: g2 unmoved at m1, leaves at the activation in between
                if pat == 'I':
                    fix(g2, 0, pR); fix(g2, 1, pR, neq=True); fix(g2, 2, pR, neq=True)
                elif pat == 'II':
                    fix(g2, 0, pR); fix(g2, 2, pR, neq=True)
                else:
                    fix(g2, 0, pR); fix(g2, 1, pR); fix(g2, 2, pR, neq=True)
        if is_float('w1'):
            m.Add(F[w1]['m0'] == 0)
            if pat == 'I':
                fix(w1, 0, pR, neq=True); fix(w1, 1, pR); fix(w1, 2, pR)
            elif pat == 'II':
                fix(w1, 0, pR, neq=True); fix(w1, 2, pR)
                if j == 1:
                    fix(w1, 1, pR, neq=True)
            else:
                fix(w1, 0, pR, neq=True); fix(w1, 1, pR, neq=True); fix(w1, 2, pR)
        if j == 2 and is_float('w2'):
            m.Add(F[w2]['m0'] == 0)
            if pat == 'I':
                fix(w2, 0, pR, neq=True); fix(w2, 1, pR); fix(w2, 2, pR)
            else:
                fix(w2, 0, pR, neq=True); fix(w2, 1, pR, neq=True); fix(w2, 2, pR)
        # II, j = 2: the activation in between is before or after the second entry
        if pat == 'II' and j == 2:
            # pre  <=> g2 has left R by epoch 2 <=> w1 is in R in epoch 2
            if g2 in F and w1 in F:
                m.Add(F[g2]['pe'][1][pR] + F[w1]['pe'][1][pR] == 1)
            elif w1 == 'a':
                fix(g2, 1, pR, neq=True)            # KA is the activation in between
            elif w1 == 'b':
                fix(g2, 1, pR)                      # KB is the activation in between
        # S roles
        Etms = EPOCH[tms]
        smoved = []
        for s in sroles:
            v = R(s)
            if v in F:
                fix(v, Etms, pS)
            smoved.append(mv[v][tms])
        # [start] every sending K4 has a moved member (the arrival)
        if tms < self.TMAX:
            self.at_least_one(smoved)
        self.at_least_one([mv[v][tm1] for v in Rm1[2:]])
        # a (b) is a member of the next sending K4 = S, not consecutive: another member arrived later
        if a_in_next_S:
            others = [F[R(s)]['ch12'] for s in sroles if R(s) != 'a' and R(s) in F]
            if isinstance(c12, int):
                if c12 == 0:
                    self.at_least_one(others)
            else:
                self.at_least_one([c12] + others)
        if b_in_next_S:
            others = [F[R(s)]['ch23'] for s in sroles if R(s) != 'b' and R(s) in F]
            if isinstance(c56, int):
                if c56 == 0:
                    self.at_least_one(others)
            else:
                self.at_least_one([c56] + others)
        # entrants unmoved at their K4, arrivals moved
        for t in self.KS:
            ar = arrival_role(t)
            if ar is not None and ar in F:
                m.Add(mv[ar][t] == 1)
        # [D4] pattern I: the members of R at m2 never move again
        if pat == 'I' and o['d4']:
            for v in Rm2[1:]:
                if v in F:
                    m.Add(F[v]['ch23'] == 0)

        # ---- adjacency ---------------------------------------------------------------
        adj = [[0] * n for _ in range(n)]
        for x in range(n):
            for y in range(x + 1, n):
                b_ = m.NewBoolVar('adj_%s_%s' % (V[x], V[y]))
                adj[x][y] = adj[y][x] = b_
                for v in (V[x], V[y]):
                    if v in pool:
                        m.AddImplication(present[v].Not(), b_.Not())
        self.adj = adj
        A = lambda x, y: adj[self.idx[x]][self.idx[y]]
        self.A = A

        # ---- unnamed neighbours ------------------------------------------------------
        trajs = []
        for p in PARTS:
            trajs.append((p, p, p))
        for p in PARTS:
            for q in PARTS:
                if p != q:
                    trajs.append((p, q, q))
                    trajs.append((p, p, q))
        self.trajs = trajs
        cnt = {}
        for v in V:
            for tau in trajs:
                c = m.NewIntVar(0, 9, 'c_%s_%d%d%d' % ((v,) + tau))
                cnt[v, tau] = c
                if v in pool:
                    m.Add(c == 0).OnlyEnforceIf(present[v].Not())
                if tau[0] != tau[1] and c12 is not 0:
                    self.lin_if(lambda c=c: m.Add(c == 0), [c12])
                if tau[1] != tau[2] and c56 is not 0:
                    self.lin_if(lambda c=c: m.Add(c == 0), [c56])
        self.cnt = cnt

        nbcache = {}

        def nb(v, w, t, p):
            """literal: w is a neighbour of v placed in part p at time t (w named)"""
            if v == w:
                return 0
            l = inp[w][t][p]
            if l is 0:
                return 0
            a_ = A(v, w)
            if l is 1:
                return a_
            return self.lit_and(a_, l)
        self.nb = nb

        def UNN(v, t, p):
            return sum(cnt[v, tau] for tau in trajs if tau[self.EP[t]] == p)
        self.UNN = UNN
        Dcache = {}

        def D(v, t, p):
            key = (v, t, p)
            if key not in Dcache:
                terms = [nb(v, w, t, p) for w in V if w != v]
                terms = [x for x in terms if x is not 0]
                Dcache[key] = sum(terms) + UNN(v, t, p)
            return Dcache[key]
        self.D = D

        # [deg] 8 <= d(v) <= 9  (9-critical, Delta = 9)
        deg = {}
        for v in V:
            dv = sum(A(v, w) for w in V if w != v) + sum(cnt[v, tau] for tau in trajs)
            deg[v] = dv
            if v in pool:
                m.Add(dv <= 9)
                m.Add(dv >= 8).OnlyEnforceIf(present[v])
            else:
                m.Add(dv <= 9)
                m.Add(dv >= 8)
        self.deg = deg
        # [lambda] vertices that leave P3, and vertices that enter P3, have degree 9
        if o['lam']:
            for v in ('a', 'b', 'e1', 'e2', 'e3'):
                m.Add(deg[v] == 9)
            for v, f in F.items():
                for (Ea, Eb, ch) in ((0, 1, f['ch12']), (1, 2, f['ch23'])):
                    for E in (Ea, Eb):
                        self.lin_if(lambda v=v: m.Add(deg[v] == 9), [ch, f['pe'][E][3]])

        # ---- active components -------------------------------------------------------
        # act[v][t]: v is in the active K4 at time t (K-type states)
        act = {v: [0] * 8 for v in V}
        for t in self.KS:
            for v in K4[t]:
                act[v][t] = 1
        # KA, KB: defined by adjacency to a (b) inside its new part
        memK = {2: {}, 5: {}}
        for t, z, pz in ((2, 'a', al), (5, 'b', be)):
            for v in V:
                if v == z:
                    continue
                memK[t][v] = nb(z, v, t, pz)
            act[z][t] = 1
            for v in V:
                if v != z:
                    act[v][t] = memK[t][v]
            # forced naming: the three members other than z are named or pool vertices (pool >= 6 suffices)
            m.Add(UNN(z, t, pz) == 0)
            m.Add(sum(x for x in memK[t].values() if x is not 0) == 3)
        self.act, self.memK = act, memK
        # consistency of KA/KB with a listed K4 when consecutive
        for (tk, tK, c) in ((2, 3, c12), (5, 6, c56)):
            if c is 0:
                continue
            z = 'a' if tk == 2 else 'b'
            for v in K4[tK]:
                if v != z:
                    self.imp([c], A(z, v))
        # ---- pool purposes -----------------------------------------------------------
        # late mates: named vertices in the component of a (in part alpha) in epochs 2, 3 or of b in epoch 3
        late = {}
        for v in V:
            ls = []
            if v != 'a':
                ls += [nb('a', v, 3, al), nb('a', v, 6, al)]
            if v != 'b':
                ls += [nb('b', v, 6, be)]
            late[v] = [x for x in ls if x is not 0]
        self.late = late
        if poolL:
            # forced naming of the components of a and b after KA / KB.  Each of these clubs is active at
            # most twice more before the third entry, one arrival each time: at most 2 + 2 new vertices.
            assert len(poolL) >= 4
            m.Add(UNN('a', 3, al) == 0)
            if self.TMAX == 8:
                m.Add(UNN('a', 6, al) == 0)
                m.Add(UNN('b', 6, be) == 0)
        # departed originals (K2X.md 8(d)), for R at its first listed send and for S at its send
        self.do = {}
        if poolH:
            assert len(poolH) >= 3
            if tm1 < self.TMAX:
                self.departed_originals(tm1, Rm1, pR)
            if tms < self.TMAX:
                self.departed_originals(tms, Sms, pS)
        # entrants whose neighbours are all named
        for e in o['name_e']:
            for tau in trajs:
                m.Add(cnt[e, tau] == 0)
        need = 4 * len(o['name_e'])
        assert len(poolN) >= need, 'poolN too small for forced naming of the entrants neighbourhoods'
        isdo = {v: [d[v] for d in self.do.values() if v in d] for v in V}
        for grp in (poolA, poolL, poolH, poolN):
            for i in range(len(grp) - 1):
                m.AddImplication(present[grp[i + 1]], present[grp[i]])     # symmetry: use each group in order
        for v in poolA:
            m.AddBoolOr([present[v].Not(), memK[2][v], memK[5][v]])
        for v in poolL + poolH + poolN:
            # a vertex with several purposes is represented in the first group that fits
            for l in (memK[2][v], memK[5][v]):
                if l is not 0:
                    m.Add(l == 0)
        for v in poolL:
            self.at_least_one([present[v].Not()] + late[v])
        for v in poolH + poolN:
            for l in late[v]:
                m.Add(l == 0)
        for v in poolH:
            self.at_least_one([present[v].Not()] + isdo[v])
        for v in poolN:
            for l in isdo[v]:
                m.Add(l == 0)
            self.at_least_one([present[v].Not()] + [A(v, e) for e in o['name_e']])
        # symmetry among poolA: the pool members of KA come first
        for i in range(len(poolA) - 1):
            x, y = poolA[i], poolA[i + 1]
            if memK[2][x] is not 0 and memK[2][y] is not 0:
                m.AddImplication(memK[2][y], memK[2][x])
        # ---- [lineage] a vertex stays in its component while it does not move --------
        if o['lineage']:
            for v in V:
                if v not in ('a',):
                    # in a's component in epoch 2 and already in part alpha at t2  =>  member of KA
                    self.imp([nb('a', v, 3, al), inp[v][2][al]], memK[2][v])
                    # in a's component in epoch 3 and already in part alpha at t5  =>  in a's component at t5
                    self.imp([nb('a', v, 6, al), inp[v][5][al]], nb('a', v, 5, al))
                if v not in ('b',):
                    self.imp([nb('b', v, 6, be), inp[v][5][be]], memK[5][v])

        # ---- [A] sending K4s ---------------------------------------------------------
        for t in self.KS:
            p, q = K4part[t], 1 - K4part[t]
            mem = K4[t]
            for v in mem:
                assert inp[v][t][p] is 1 or v in F, (case, v, t)
                if v in F:
                    m.Add(inp[v][t][p] == 1)
            for x, y in itertools.combinations(mem, 2):
                m.Add(A(x, y) == 1)
            for v in mem:
                self.view_K4(v, t, p, unmoved_s3f=o['s3f'])
            ent = {0: 'e1', 3: 'e2', 6: 'e3'}[t]
            assert ent in mem
        # ---- [A'] KA, KB --------------------------------------------------------------
        for t, z, pz in ((2, 'a', al), (5, 'b', be)):
            self.view_K4(z, t, pz, unmoved_s3f=False)
            for v in V:
                if v == z or memK[t][v] is 0:
                    continue
                self.view_K4(v, t, pz, unmoved_s3f=False, cond=memK[t][v])
            for x, y in itertools.combinations([v for v in V if v != z], 2):
                self.imp([memK[t][x], memK[t][y]], A(x, y))
            # the K4 is at most the third activation of its club (no earlier bad event): an unmoved member
            um = []
            for v in V:
                if v != z and memK[t][v] is not 0:
                    um.append(self.lit_and(memK[t][v], self.neg(mv[v][t])))
            self.at_least_one(um)
        # ---- [mid] j = 2 and the activation in between is KA (a = w1) or KB (b = w1) ---
        if j == 2 and R('w1') in ('a', 'b'):
            z = R('w1')
            t = 2 if z == 'a' else 5
            ep = Rent[1]
            for v in (ep, g1, g2):
                m.Add(A(z, v) == 1)                  # the K4 is {w1, e', g1, g2}
            Enext = EPOCH[t] + 1
            q = 1 - pR
            to3 = F[g2]['pe'][Enext][3]              # g2 is the vertex that leaves this K4
            # g2 moves to the other 3-part: it has exactly 3 neighbours there (definition of a move)
            self.lin_if(lambda: m.Add(D(g2, t, q) == 3), [to3.Not()])
            # g2 enters P3: exactly 2 neighbours there, and S3F failed, so the unmoved e' has 4 in q
            self.lin_if(lambda: m.Add(D(g2, t, 3) == 2), [to3])
            self.lin_if(lambda: m.Add(D(ep, t, q) == 4), [to3])
            self.lin_if(lambda: m.Add(D(g2, t, q) == 4), [to3])
        # ---- [B] triangles -----------------------------------------------------------
        for t in self.TS:
            tri = TRI[t]
            for x, y in itertools.combinations(tri, 2):
                m.Add(A(x, y) == 1)
            for v in tri:
                m.Add(D(v, t, 3) == 2)              # the triangle is a whole component of P3 + u
                for q in (0, 1):
                    m.Add(D(v, t, q) >= 3)          # [5a/col]
                    m.Add(D(v, t, q) <= 4)          # [4(5)]
                    self.lemma4_3part(v, t, q, cond=1)
                    self.lemma6a(v, t, q, cond=1)
        # exits: a leaves T1 for alpha, b leaves T2 for beta (exactly 3 neighbours there)
        m.Add(D('a', 1, al) == 3)
        m.Add(D('b', 4, be) == 3)
        # ---- [C] Z is a K2 component -------------------------------------------------
        for t, (y1, y2) in [(t_, y_) for t_, y_ in ZK2.items() if t_ < self.TMAX]:
            m.Add(A(y1, y2) == 1)
            m.Add(D(y1, t, 3) == 1)
            m.Add(D(y2, t, 3) == 1)

        # ---- [D] clubs: K3 full components ------------------------------------------
        if o['clubs']:
            for v in V:
                for t in range(self.TMAX):
                    for p in (0, 1):
                        l = inp[v][t][p]
                        if l is 0:
                            continue
                        a_ = act[v][t]
                        cv = self.club[v]
                        if a_ is 0:
                            self.lin_if(lambda: m.Add(D(v, t, p) == 2), [l, cv])
                        elif a_ is 1:
                            self.lin_if(lambda: m.Add(D(v, t, p) == 3), [l, cv])
                        else:
                            self.lin_if(lambda: m.Add(D(v, t, p) == 2), [l, cv, a_.Not()])
                            self.lin_if(lambda: m.Add(D(v, t, p) == 3), [l, cv, a_])
            # clique closure inside a 3-part (components of club vertices are cliques)
            seen = set()
            for t in range(self.TMAX):
                for p in (0, 1):
                    for v in V:
                        lv = inp[v][t][p]
                        if lv is 0:
                            continue
                        if v in self.poolN:
                            lv = self.lit_and(lv, self.club[v])
                        for w in V:
                            if w == v:
                                continue
                            nvw = nb(v, w, t, p)
                            if nvw is 0:
                                continue
                            for z in V:
                                if z in (v, w):
                                    continue
                                nvz = nb(v, z, t, p)
                                if nvz is not 0 and self.idx[w] < self.idx[z]:
                                    key = ('c1', self.key(lv), self.key(nvw), self.key(nvz))
                                    if key not in seen:
                                        seen.add(key)
                                        self.imp([lv, nvw, nvz], A(w, z))
                                nwz = nb(w, z, t, p)
                                if nwz is not 0:
                                    key = ('c2', self.key(lv), self.key(nvw), self.key(nwz), self.idx[v], self.idx[z])
                                    if key not in seen:
                                        seen.add(key)
                                        self.imp([lv, nvw, nwz], A(v, z))
                            # same unnamed members of the component
                            key = ('u', self.key(lv), self.key(nvw), EPOCH[t], p, self.idx[v], self.idx[w])
                            if key not in seen and self.idx[v] < self.idx[w]:
                                seen.add(key)
                                self.lin_if(lambda: m.Add(UNN(v, t, p) == UNN(w, t, p)), [lv, nvw])

        # ---- [E] C1: every 3-part vertex closes an odd cycle in P3 -------------------
        if o['c1']:
            for v in V:
                for t in range(self.TMAX):
                    l3 = inp[v][t][3]
                    if l3 is 1:
                        continue
                    cond = [present[v]] + ([l3.Not()] if l3 is not 0 else [])
                    if t in ZK2:
                        y1, y2 = ZK2[t]
                        self.lin_if(lambda: m.Add(D(v, t, 3) >= 2), cond)
                        if v not in (y1, y2):
                            x = m.NewBoolVar('')
                            m.Add(A(v, y1) + A(v, y2) == 1).OnlyEnforceIf(x)
                            m.Add(A(v, y1) + A(v, y2) != 1).OnlyEnforceIf(x.Not())
                            self.lin_if(lambda: m.Add(D(v, t, 3) >= 3), cond + [x])
                    else:
                        tri = TRI[t]
                        for u in tri:
                            y1, y2 = [y for y in tri if y != u]
                            self.lin_if(lambda: m.Add(D(v, t, 3) - A(v, u) >= 2), cond)
                            x = m.NewBoolVar('')
                            m.Add(A(v, y1) + A(v, y2) == 1).OnlyEnforceIf(x)
                            m.Add(A(v, y1) + A(v, y2) != 1).OnlyEnforceIf(x.Not())
                            self.lin_if(lambda: m.Add(D(v, t, 3) - A(v, u) >= 3), cond + [x])
        # ---- [F] shift between the 3-parts (size-first sigma-minimality) -------------
        if o['f6']:
            for v in V:
                for t in range(self.TMAX):
                    for p in (0, 1):
                        l = inp[v][t][p]
                        if l is 0:
                            continue
                        # d_own (without the uncoloured vertex) is 2 for a club vertex, so d_other >= 2
                        self.lin_if(lambda: m.Add(D(v, t, 1 - p) >= 2), [l, self.club[v]])
        # ---- [J] components of P3 that are entered or left are paths ----------------
        for v in V:
            for t in range(self.TMAX):
                l3 = inp[v][t][3]
                if l3 is 0:
                    continue
                self.lin_if(lambda: m.Add(D(v, t, 3) <= 2), [l3, self.club[v]])
                self.lin_if(lambda: m.Add(D(v, t, 3) >= 1), [l3, self.club[v]])
        # no triangle inside P3 other than the active one (P3 minus the uncoloured vertex is bipartite)
        for t in range(self.TMAX):
            cand = [v for v in V if inp[v][t][3] is not 0]
            for x, y, z in itertools.combinations(cand, 3):
                if t in TSTATES and set((x, y, z)) == set(TRI[t]):
                    continue
                self.imp([inp[x][t][3], inp[y][t][3], inp[z][t][3], A(x, y), A(x, z)], self.neg(A(y, z)))

        # ---- [excl] the case says which listed clubs a and b do NOT join ------------
        if o['excl']:
            self.exclusions(Rm1, Rm2, Sms, Rent, Sent)

        # ---- [K6] omega <= 5 ---------------------------------------------------------
        self.k6_lazy = False
        if o['k6']:
            if n <= 20:
                for S6 in itertools.combinations(range(n), 6):
                    m.AddBoolOr([adj[x][y].Not() for x, y in itertools.combinations(S6, 2)])
            else:
                self.k6_lazy = True
                nr = len(names)
                for S6 in itertools.combinations(range(nr), 6):
                    m.AddBoolOr([adj[x][y].Not() for x, y in itertools.combinations(S6, 2)])

        if o['exch']:
            self.exchanges()
        if o['vm']:
            self.virtual_moves(o['vm'])

    # ------------------------------------------------------------------
    def key(self, l):
        return l if isinstance(l, int) else l.Index()

    def at_least_one(self, lits):
        ls = [l for l in lits if l is not 0 and l is not False]
        if any(l is 1 or l is True for l in ls):
            return
        if not ls:
            self.m.AddBoolOr([self.FALSE])
        else:
            self.m.AddBoolOr(ls)

    def view_K4(self, v, t, p, unmoved_s3f, cond=1, l6a=True):
        """v is a member of the active K4 in the 3-part p at time t; take v as the uncoloured vertex."""
        m, D, o = self.m, self.D, self.o
        q = 1 - p
        c = [cond]
        self.lin_if(lambda: m.Add(D(v, t, p) == 3), c)                  # [4(1)] K4 is a whole component
        self.lin_if(lambda: m.Add(D(v, t, q) >= 3), c)                  # [col] else 8-colourable
        self.lin_if(lambda: m.Add(D(v, t, q) <= 4), c)                  # [4(5)]
        self.lin_if(lambda: m.Add(D(v, t, 3) >= 2), c)                  # [col]
        self.lin_if(lambda: m.Add(D(v, t, 3) <= 3), c)                  # [4(5)]
        if unmoved_s3f:
            um = self.neg(self.mv[v][t])
            self.lin_if(lambda: m.Add(D(v, t, q) == 4), c + [um])       # [S3F fails]
            self.lin_if(lambda: m.Add(D(v, t, 3) == 2), c + [um])       # [Pairing]
        self.lemma4_3part(v, t, q, cond)
        self.lemma4_P3(v, t, cond)
        if l6a:
            self.lemma6a(v, t, q, cond)

    def lemma4_3part(self, u, t, q, cond):
        """[4(2)] u uncoloured with exactly 3 neighbours in the 3-part q: they are a K3 whole component."""
        if not self.o['l4']:
            return
        m, D, nb, V, A = self.m, self.D, self.nb, self.V, self.A
        b3 = m.NewBoolVar('')
        self.lin_if(lambda: m.Add(D(u, t, q) == 3), [cond, b3])
        self.lin_if(lambda: m.Add(D(u, t, q) >= 4), [cond, b3.Not()])
        for x in V:
            if x == u:
                continue
            nx = nb(u, x, t, q)
            if nx is 0:
                continue
            self.lin_if(lambda: m.Add(D(x, t, q) == 2), [cond, b3, nx])
            self.lin_if(lambda: m.Add(self.UNN(x, t, q) == self.UNN(u, t, q)), [cond, b3, nx])
            for y in V:
                if y in (u, x):
                    continue
                ny = nb(u, y, t, q)
                if ny is not 0 and self.idx[x] < self.idx[y]:
                    self.imp([cond, b3, nx, ny], A(x, y))
                nxy = nb(x, y, t, q)
                if nxy is not 0:
                    self.imp([cond, b3, nx, nxy], A(u, y))

    def lemma4_P3(self, u, t, cond):
        """[4(2), r=2] u uncoloured (in a 3-part) with exactly 2 neighbours in P3: each has exactly one P3-neighbour."""
        if not self.o['l4']:
            return
        m, D, nb, V = self.m, self.D, self.nb, self.V
        b2 = m.NewBoolVar('')
        self.lin_if(lambda: m.Add(D(u, t, 3) == 2), [cond, b2])
        self.lin_if(lambda: m.Add(D(u, t, 3) >= 3), [cond, b2.Not()])
        for x in V:
            if x == u:
                continue
            nx = nb(u, x, t, 3)
            if nx is 0:
                continue
            self.lin_if(lambda: m.Add(D(x, t, 3) == 1), [cond, b2, nx])

    def lemma6a(self, u, t, q, cond):
        """[6(a)] u uncoloured, T a K3 whole component of the 3-part q, u has at most 4 neighbours in q:
        u is complete to T or has exactly one neighbour in T and three outside."""
        if not self.o['l6a']:
            return
        m, D, nb, V, A = self.m, self.D, self.nb, self.V, self.A
        for x in V:
            if x == u:
                continue
            nx = nb(u, x, t, q)
            if nx is 0:
                continue
            if x in self.poolN:
                nx = self.lit_and(nx, self.club[x])
            for y in V:
                if y in (u, x):
                    continue
                nxy = nb(x, y, t, q)          # y is in the component of x (club vertex, clique component)
                if nxy is 0:
                    continue
                # u ~ x, y in T, u not adjacent to y  =>  u has 3 neighbours outside T, so d_q(u) = 4
                self.lin_if(lambda: m.Add(D(u, t, q) == 4), [cond, nx, nxy, self.neg(A(u, y))])
                # and then no second neighbour in T: for z in T, z != x: u not adjacent to z
                for z in V:
                    if z in (u, x, y):
                        continue
                    nxz = nb(x, z, t, q)
                    if nxz is 0:
                        continue
                    # u ~ x, u ~ y (two neighbours in T)  => complete to T
                    self.imp([cond, nx, nxy, A(u, y), nxz], A(u, z))
                # two named neighbours x, y in T and the third member unnamed: it is an unnamed q-neighbour of u
                if self.idx[x] < self.idx[y]:
                    self.lin_if(lambda: m.Add(self.UNN(u, t, q) >= self.UNN(x, t, q)), [cond, nx, nxy, A(u, y)])

    def exclusions(self, Rm1, Rm2, Sms, Rent, Sent):
        """a 'new' exit does not join a listed club whose membership would make it a listed role."""
        m, case, A, inp = self.m, self.case, self.A, self.inp
        pat, j, al, be = case.pattern, case.j, case.alpha, case.beta
        pR, pS = self.pR, self.pS
        a_roles, b_roles = self.rolesof['a'], self.rolesof['b']
        a_new, b_new = (a_roles == ['a']), (b_roles == ['b'])

        def not_adj_in_part(z, v, t, p):
            # z and v in the same 3-part p at time t, in different components
            if v == z:
                return
            l = inp[v][t][p]
            if l is 0:
                return
            self.imp([l], self.neg(A(z, v)))
        # club R at t2 / t5, club S at t2 / t5: members that are certainly in it when placed in its part
        if pat == 'I':
            R_t2 = [Rm1[1], Rm1[2], Rm1[3]]                 # e2, g1, g2  (between m1 and the next activation)
            R_t5 = Rm2[1:]                                   # after m2, for ever (D4)
            S_t2 = S_t5 = [Sent] + Sms[1:]                   # those placed in pS are in S's club
        elif pat == 'II':
            R_t2 = [Rm1[1], Rm1[2], Rm1[3]]
            R_t5 = [Rent[1], Rm1[2]] + [v for v in (Rm1[3], Rm2[2]) if True]   # e3, g1, and g2 / w1 if placed in pR
            S_t2 = [Sent] + Sms[1:]
            S_t5 = None                                      # b may join S's leftover (not a listed role)
        else:
            R_t2 = [Rent[0], Rent[1], Rm1[3]]                # e2, e3, g2 if placed in pR (g1 arrives later)
            R_t5 = [Rm1[1], Rm1[2], Rm1[3]]                  # e3, g1, g2
            S_t2 = S_t5 = None                               # joining S's leftover is not a listed role
        if a_new:
            if al == pR:
                for v in R_t2:
                    not_adj_in_part('a', v, 2, pR)
            if al == pS and S_t2 is not None:
                for v in S_t2:
                    not_adj_in_part('a', v, 2, pS)
        if b_new:
            if be == pR:
                for v in R_t5:
                    not_adj_in_part('b', v, 5, pR)
            if be == pS and S_t5 is not None:
                for v in S_t5:
                    not_adj_in_part('b', v, 5, pS)

    def departed_originals(self, t, mem, p):
        """[8(d)] the sending K4 `mem` (in part p, at time t) with k moved members is the k-th activation of its
        club, so k-1 originals have left before.  Each of them is, at time t: moved, in the other 3-part
        (not in P3: it would be a third P3-neighbour of the entrant), adjacent to every unmoved member,
        to the other departed originals and to at least one moved member (the arrival of the K4 it left).
        It never moves again.  All of them are named (roles, or pool vertices; 3 pool vertices of group H
        suffice: R at m1 is at most a second activation, S at most a third)."""
        m, V, A, inp, mv = self.m, self.V, self.A, self.inp, self.mv
        q = 1 - p
        do = {}
        for x in V:
            if x in mem or x in ('a', 'b', 'e1', 'e2', 'e3') or x in self.poolN:
                continue
            l = inp[x][t][q]
            if l is 0:
                continue
            d = m.NewBoolVar('do_%d_%s' % (t, x))
            do[x] = d
            self.imp([d], l)
            self.imp([d], mv[x][t])
            self.imp([d], self.present[x])
            f = self.floats[x]
            # x was an original of the club: before its move it was in part p (visible only if it moved in a gap)
            if EPOCH[t] >= 1:
                self.imp([d, f['ch12']], f['pe'][0][p])
            if EPOCH[t] == 2:
                self.imp([d, f['ch23']], f['pe'][1][p])
                # ch23 would mean it moved after t6: impossible for a vertex moved before t6
            for v in mem:
                um = self.neg(mv[v][t])
                self.imp([d, um], A(x, v))
            arr = []
            for v in mem:
                if mv[v][t] is 0:
                    continue
                arr.append(self.lit_and(mv[v][t], A(x, v)))
            self.at_least_one([d.Not()] + arr)
        for x, y in itertools.combinations(list(do), 2):
            self.imp([do[x], do[y]], A(x, y))
        k = sum(mv[v][t] for v in mem)
        m.Add(sum(do.values()) == k - 1)
        self.do[t] = do

    # ------------------------------------------------------------------ Stage 3
    def add_vstate(self, t, u, q):
        """a virtual placement: as at time t, but u is placed in the 3-part q.  Returns its index."""
        for v in self.V:
            if v == u:
                self.inp[v].append({p: (1 if p == q else 0) for p in PARTS})
            else:
                self.inp[v].append(self.inp[v][t])
            self.mv[v].append(self.mv[v][t])
        self.EP.append(self.EP[t])
        return len(self.EP) - 1

    def virtual_moves(self, level):
        """[virtual move] (Exchange.lean virtual_move0/1; K2X.md 9(g)).  u uncoloured with exactly 3 neighbours
        in a 3-part q that is not its own: they are a K3 whole component T (Lemma 4(2)), and for every x in T
        the partition with x uncoloured and u put into q is again size-first minimum.  In it x is the
        uncoloured vertex of the K4 (T - x) + x + u, so the facts for an uncoloured vertex hold for x:
        the colouring bounds, 4(5), 4(2) (3-part and P3), and (level 2) Lemma 6(a)."""
        m, D, nb, V = self.m, self.D, self.nb, self.V
        views = []
        for t in self.KS:
            for v in self.K4[t]:
                views.append((v, t, self.K4part[t]))
        views.append(('a', 2, self.case.alpha))
        views.append(('b', 5, self.case.beta))
        for t in self.TS:
            for v in self.TRI[t]:
                views.append((v, t, 3))
        for (u, t, pu) in views:
            for q in (0, 1):
                if q == pu:
                    continue
                b3 = m.NewBoolVar('')
                m.Add(D(u, t, q) == 3).OnlyEnforceIf(b3)
                m.Add(D(u, t, q) != 3).OnlyEnforceIf(b3.Not())
                tv = self.add_vstate(t, u, q)
                for x in V:
                    if x == u or x in self.poolN:
                        continue
                    nx = nb(u, x, t, q)
                    if nx is 0:
                        continue
                    cond = self.lit_and(b3, nx)
                    self.view_K4(x, tv, q, unmoved_s3f=False, cond=cond, l6a=(level >= 2))
                    if pu != 3 and t in self.K4:
                        # Lemma 6(a) for x and the K3 that u leaves behind (a whole component of part pu)
                        rest = [w for w in self.K4[t] if w != u]
                        if x not in rest:
                            cntr = sum(self.A(x, w) for w in rest)
                            self.lin_if(lambda: m.Add(cntr != 2), [cond])
                            one = m.NewBoolVar('')
                            m.Add(cntr == 1).OnlyEnforceIf(one)
                            m.Add(cntr != 1).OnlyEnforceIf(one.Not())
                            self.lin_if(lambda: m.Add(D(x, tv, pu) == 4), [cond, one])

    def exchanges(self):
        """[no sigma-lowering exchange] (Exchange.lean no_lower0/1/b) for the uncoloured views and named x:
        u uncoloured, x in part A, d_{A-x}(u) <= 2 (3-part) or <= 1 (P3)  =>  d_A(x) <= d_{A-x}(u).
        d_A(x) is counted in the partition, i.e. without u."""
        m, D, nb, V, A, inp = self.m, self.D, self.nb, self.V, self.A, self.inp
        views = []
        for t in self.KS:
            for v in self.K4[t]:
                views.append((v, t, self.K4part[t], 1))
        for t, z, pz in ((2, 'a', self.case.alpha), (5, 'b', self.case.beta)):
            views.append((z, t, pz, 1))
            for v in V:
                if v != z and self.memK[t][v] is not 0:
                    views.append((v, t, pz, self.memK[t][v]))
        for t in self.TS:
            for v in self.TRI[t]:
                views.append((v, t, 3, 1))
        for (u, t, pu, cond) in views:
            for x in V:
                if x == u:
                    continue
                for Apart in PARTS:
                    lx = inp[x][t][Apart]
                    if lx is 0:
                        continue
                    lim = 1 if Apart == 3 else 2
                    axu = A(x, u)
                    # d_{A-x}(u) = D(u,t,A) - [u~x]  (u itself is not in A as a member of the partition;
                    # if u is placed in A, D(u,t,A) counts its neighbours placed there, which is right)
                    # d_A(x) without u = D(x,t,A) - [x~u and u placed in A]
                    xu_in = axu if pu == Apart else 0
                    small = m.NewBoolVar('')
                    m.Add(D(u, t, Apart) - axu <= lim).OnlyEnforceIf(small)
                    m.Add(D(u, t, Apart) - axu >= lim + 1).OnlyEnforceIf(small.Not())
                    self.lin_if(lambda: m.Add(D(x, t, Apart) - xu_in <= D(u, t, Apart) - axu), [cond, lx, small])

    # ------------------------------------------------------------------ solve
    def solve(self, time_limit=60, workers=2, seed=0):
        t0 = time.time()
        rounds = 0
        while True:
            s = cp_model.CpSolver()
            s.parameters.max_time_in_seconds = max(1.0, time_limit - (time.time() - t0))
            s.parameters.num_search_workers = workers
            s.parameters.random_seed = seed
            st = s.Solve(self.m)
            name = {cp_model.OPTIMAL: 'SAT', cp_model.FEASIBLE: 'SAT', cp_model.INFEASIBLE: 'UNSAT',
                    cp_model.UNKNOWN: 'UNKNOWN', cp_model.MODEL_INVALID: 'INVALID'}[st]
            if name != 'SAT':
                break
            cuts = self.lazy_cuts(s)
            if not cuts:
                break
            rounds += 1
            for c in cuts:
                self.m.AddBoolOr(c)
            if time.time() - t0 > time_limit:
                name = 'UNKNOWN'
                break
        dt = time.time() - t0
        self.rounds = rounds
        cand = self.candidate(s) if name == 'SAT' else None
        return name, dt, cand

    def lazy_cuts(self, s):
        """cuts for facts that are checked on the candidate: [K6] (when not added up front) and
        [bip] the named vertices of P3 induce a bipartite graph (odd cycles of length 5, 7 besides triangles)."""
        V, n = self.V, len(self.V)
        cuts = []
        adjv = [[False] * n for _ in range(n)]
        for x in range(n):
            for y in range(x + 1, n):
                if self.val(s, self.adj[x][y]):
                    adjv[x][y] = adjv[y][x] = True
        if self.k6_lazy:
            nbrs = [set(y for y in range(n) if adjv[x][y]) for x in range(n)]
            found = []

            def ext(clique, cand):
                if len(clique) == 6:
                    found.append(list(clique))
                    return
                for v in sorted(cand):
                    if len(found) >= 20:
                        return
                    ext(clique + [v], {w for w in cand if w > v and w in nbrs[v]})
            ext([], set(range(n)))
            for S6 in found:
                cuts.append([self.adj[x][y].Not() for x, y in itertools.combinations(S6, 2)])
        return cuts

    def val(self, s, l):
        if isinstance(l, int):
            return l
        return int(s.BooleanValue(l))

    def candidate(self, s):
        V = self.V
        pres = [v for v in V if self.val(s, self.present[v])]
        out = dict(vertices=pres, roles={v: self.rolesof.get(v, []) for v in pres if v in self.rolesof}, edges=[], parts={}, moved={}, unnamed={})
        for x, y in itertools.combinations(pres, 2):
            if self.val(s, self.A(x, y)):
                out['edges'].append([x, y])
        for v in pres:
            out['parts'][v] = ''.join(str([p for p in PARTS if self.val(s, self.inp[v][t][p])][0]) for t in range(8))
            out['moved'][v] = ''.join(str(self.val(s, self.mv[v][t])) for t in range(8))
            un = {''.join(map(str, tau)): s.Value(self.cnt[v, tau]) for tau in self.trajs if s.Value(self.cnt[v, tau])}
            if un:
                out['unnamed'][v] = un
        out['cons12'] = self.val(s, self.c12)
        out['cons56'] = self.val(s, self.c56)
        return out


def run_case(d, opts=None, time_limit=60, workers=2):
    case = Case(d)
    t0 = time.time()
    M = K2Model(case, opts)
    tb = time.time() - t0
    st, dt, cand = M.solve(time_limit, workers)
    return dict(id=case.id, case=repr(case), verdict=st, build_s=round(tb, 2), solve_s=round(dt, 2), candidate=cand)


if __name__ == '__main__':
    cases = json.load(open('cases_labelled.json'))
    sel = sys.argv[1:]
    for d in cases:
        if sel and d['id'] not in sel:
            continue
        r = run_case(d, time_limit=120)
        print(r['id'], r['case'], r['verdict'], r['build_s'], r['solve_s'], flush=True)
        if r['candidate'] and len(sel) == 1:
            print(json.dumps(r['candidate'], indent=1))
