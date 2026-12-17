#!/usr/bin/env python3
"""Round 2 statement tests.  Reuses Inst from check.py (round 1, unchanged).

Pi_t-minimum (generalised): among ALL admissible partitions (every v), |S_t| maximum for a chosen 2-part t, then sigma
minimum ("PiS" set, what ./enum2 dumps), then c minimum ("PiC" set).

Statements (v special, d_i(u) = neighbours of u in S_i, home = part j with d_j(v) = r_j):
 L4(1)  [PiS]  every home j of v: component of v in G[S_j+v] is r_j-regular (K_{r_j+1} / odd cycle).
 L1     [PiS]  every move (re-home to u in A) stays in PiS with the same c (so PiC is closed under moves).
 C1     [any max-|S_t| partition; tested on PiS]  every x not in S_t + v has two neighbours in one component of G[S_t]
               in different colour classes (G[S_t + x] has an odd cycle).
 F6 by direction [PiS]: y in S_a, b != a, d_b(y) < r_b and d_b(y) < d_a(y) is a violation of F6.  Directions:
               'into t' (b = t), 'between others' (a, b != t), 'out of t' (a = t; this is the direction SIZE_FIRST says is lost).
 L2pi   [PiS]  d_t(v) = 2, z a neighbour of v in S_t, y outside S_t + v: q = d_{S_t - z}(y) + [v~y] >= 2.
 T4a    [any admissible; tested]  d_t(v) = 2 with neighbours z, z': each of them has >= r_i neighbours in every S_i, i != t.
 S      [sigma-level, equal sizes]  q in S_t, x in S_p (p != t), d_{S_t - q}(x) <= 1 and d_{S_p - x}(q) <= r_p - 1  =>
               d_{S_t-q}(x) - d_p(x) + d_{S_p-x}(q) - d_{S_t}(q) >= 0.
 T1     = round-1 'L5 static' restricted to t (pure twin x in a K3 component of a part with r_b >= 3  =>  d_b(z), d_b(z') >= 4).
 T2     [sigma-level]  v = y special, N_{S_t}(v) = {z,z'}, z !~ z', x pure twin (K3 component {x,m,m'} of S_b, r_b = 3,
               x ~ v, N_{S_t}(x) = {z,z'}), and d_b(z) = d_b(z') = 4 (the profile Delta = 9 forces)  =>
               (i) not both of z, z' are adjacent to a mate of x; (ii) if z' is adjacent to a mate, the three S_b-neighbours
               of z other than x form a K3 full component of S_b with no neighbour z'.
 ROT    as in round 1, restricted to t.
"""
import collections, networkx as nx
from check import Inst, bits, pc
STATS2 = ['L4(1)', 'L1', 'C1', 'C1 fails', 'F6 into t', 'F6 between others', 'F6 out of t', 'L2pi', 'T4a', 'S', 'S tie', 'T1', 'T1strict', 'T2', 'ROT1', 'ROT2']

def two_colour(inst, mask):
    """returns dict vertex -> (component id, colour) for bipartite G[mask]"""
    out = {}
    for ci, comp in enumerate(inst.comps(mask)):
        start = (comp & -comp).bit_length() - 1; col = {start: 0}; st = [start]
        while st:
            u = st.pop()
            for w in bits(inst.adj[u] & comp):
                if w not in col: col[w] = 1 - col[u]; st.append(w)
                elif col[w] == col[u]: raise ValueError('not bipartite')
        for u, c in col.items(): out[u] = (ci, c)
    return out

def test2(inst, P, t, pi=True, maxviol=3):
    r, adj, s = inst.r, inst.adj, len(inst.r)
    hyp = collections.Counter(); viol = collections.Counter(); ex = collections.defaultdict(list); extra = collections.Counter()
    def bad(key, **kw):
        viol[key] += 1
        if len(ex[key]) < maxviol: ex[key].append(kw)
    SET = set((v, S) for v, _, S in P)
    C = {(v, S): sum(len(inst.comps(m)) for m in S) for v, _, S in P}
    cmin = min(C.values()); extra['PiS' if pi else 'MIN'] = len(P); extra['PiC' if pi else 'CMIN'] = sum(1 for x in C.values() if x == cmin)
    for v, sig, S in P:
        part = {}
        for i, m in enumerate(S):
            for u in bits(m): part[u] = i
        d = lambda u, i: pc(adj[u] & S[i])
        homes = [j for j in range(s) if d(v, j) == r[j]]
        if not homes: extra['no home'] += 1
        desc = dict(v=v, sigma=sig, parts=[sorted(bits(m)) for m in S], t=t)
        # L4(1), L1
        for j in homes:
            A = inst.comp_of(v, S[j] | 1 << v); hyp['L4(1)'] += 1
            ok = all(pc(adj[u] & A) == r[j] for u in bits(A)) and (pc(A) == r[j] + 1 or (r[j] == 2 and pc(A) % 2 == 1))
            if not ok: bad('L4(1)', j=j, A=sorted(bits(A)), **desc); continue
            if j == t and pc(A) >= 5: extra['active long odd cycle in t'] += 1
            for u in bits(A & ~(1 << v)):
                hyp['L1'] += 1
                S2 = list(S); S2[j] = (S[j] & ~(1 << u)) | 1 << v; S2 = tuple(S2)
                if (u, S2) not in SET or C[(u, S2)] != C[(v, S)]: bad('L1', j=j, u=u, **desc)
        # C1
        col = two_colour(inst, S[t])
        for x in part:
            if part[x] == t: continue
            nb = list(bits(adj[x] & S[t])); seen = {}
            odd = False
            for w in nb:
                ci, c = col[w]
                if seen.setdefault(ci, c) != c: odd = True
            hyp['C1'] += 1
            if not odd:
                extra['C1 fails'] += 1
                if pi: bad('C1', x=x, nbrs_in_t=nb, **desc)
        # F6 by direction
        for y in part:
            a = part[y]; da = d(y, a)
            for b in range(s):
                if b == a: continue
                db = d(y, b)
                if db < r[b]:
                    key = 'F6 into t' if b == t else ('F6 out of t' if a == t else 'F6 between others')
                    hyp[key] += 1
                    if db < da:
                        if key == 'F6 out of t' and pi: extra['F6 out of t FAILS (expected loss)'] += 1
                        else: bad(key, y=y, a=a, b=b, d_own=da, d_b=db, **desc)
        nbt = adj[v] & S[t]
        if pc(nbt) == 2:
            z1, z2 = bits(nbt)
            for z in (z1, z2):
                # T4a
                for i in range(s):
                    if i == t: continue
                    hyp['T4a'] += 1
                    if d(z, i) < r[i]: bad('T4a', z=z, i=i, **desc)
                # L2pi
                Stz = S[t] & ~(1 << z)
                for y in part:
                    if part[y] == t: continue
                    q = pc(adj[y] & Stz) + (adj[v] >> y & 1); hyp['L2pi'] += 1
                    if q <= 1:
                        extra['L2pi q<=1'] += 1
                        if pi: bad('L2pi', z=z, y=y, q=q, **desc)
            if not adj[z1] >> z2 & 1:                               # |D| >= 5: T1, T2
                for x in part:
                    b = part[x]
                    if b == t or not adj[v] >> x & 1 or adj[x] & S[t] != nbt: continue
                    own = adj[x] & S[b]; k3 = pc(own) == 2 and inst.comp_of(x, S[b]) == (own | 1 << x) and \
                        (lambda a_, b_: adj[a_] >> b_ & 1)(*bits(own)) if pc(own) == 2 else False
                    hyp['T1'] += 1; st = bool(k3) and r[b] >= 3
                    if st: hyp['T1strict'] += 1
                    need = min(r[b], d(x, b) + 1)
                    for w in (z1, z2):
                        if pc(adj[w] & S[b] & ~(1 << x)) < need: bad('T1', y=v, x=x, w=w, **desc)
                    if st and r[b] == 3 and d(z1, b) == 4 and d(z2, b) == 4:
                        hyp['T2'] += 1
                        m1 = [bool(adj[z] & own) for z in (z1, z2)]
                        if all(m1): bad('T2', part_i=True, y=v, x=x, **desc)
                        for zp, zz in ((z1, z2), (z2, z1)):           # zp adjacent to a mate -> zz's other three nbrs: K3 full component, not adjacent to zp
                            if adj[zp] & own:
                                extra['T2 (ii) hypothesis'] += 1
                                o3 = adj[zz] & S[b] & ~(1 << x); a0 = (o3 & -o3).bit_length() - 1
                                good = pc(o3) == 3 and inst.comp_of(a0, S[b]) == o3 and all(pc(adj[u] & o3) == 2 for u in bits(o3)) and not adj[zp] & o3
                                if not good: bad('T2', part_ii=True, y=v, x=x, zp=zp, zz=zz, **desc)
        # Lemma S
        for q_ in bits(S[t]):
            Stq = S[t] & ~(1 << q_); dq = pc(adj[q_] & S[t])
            for x in part:
                p = part[x]
                if p == t: continue
                dx = pc(adj[x] & Stq); dqp = pc(adj[q_] & S[p] & ~(1 << x))
                if dx <= 1 and dqp <= r[p] - 1:
                    hyp['S'] += 1; val = dx - d(x, p) + dqp - dq
                    if val == 0: hyp['S tie'] += 1
                    if val < 0: bad('S', q=q_, x=x, val=val, **desc)
        # ROT restricted to t
        for j in homes:
            if j == t: continue
            A = inst.comp_of(v, S[j] | 1 << v)
            if pc(A) != r[j] + 1 or any(pc(adj[u] & A) != r[j] for u in bits(A)): continue
            for x in bits(A & ~(1 << v)):
                nb = adj[x] & S[t]
                if pc(nb) != 2: continue
                u1, u2 = bits(nb); Cm = inst.comp_of(u1, S[t])
                if not (Cm >> u2 & 1 and pc(adj[u1] & Cm) == 1 and pc(adj[u2] & Cm) == 1 and all(pc(adj[w] & Cm) == 2 for w in bits(Cm & ~nb))):
                    bad('L4(1)', note='mate with two t-neighbours that are not path ends', x=x, **desc); continue
                rest = A & ~(1 << v) & ~(1 << x)
                for y in bits(Cm):
                    for i in range(s):
                        if i in (j, t): continue
                        hyp['ROT1'] += 1
                        if d(y, i) < min(r[i], r[j]): bad('ROT1', x=x, y=y, i=i, j=j, **desc)
                    dd = pc(adj[y] & S[j] & ~(1 << x)); hyp['ROT2'] += 1
                    if not (dd >= r[j] or (dd == r[j] - 1 and adj[y] >> v & 1 and (r[j] == 2 or adj[y] & rest == rest))): bad('ROT2', x=x, y=y, j=j, d=dd, **desc)
    return hyp, viol, ex, extra
