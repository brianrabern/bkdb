#!/usr/bin/env python3
"""Referee checker.  Tests the *general minimality forms* of the swap lemmas on sigma-minimum / (sigma,c)-minimum
admissible partitions produced by ./enum (which enumerates ALL admissible partitions for EVERY choice of v).

Setting (v-free form).  G vertex-critical, chi = k+1, r = (r_1..r_s), sum = k.  Admissible partition = (v; S_1..S_s),
S_i a partition of V - v, chi(G[S_i]) <= r_i.  sigma = edges inside the S_i, c = number of components of the G[S_i].
MIN  = all admissible partitions with sigma = sigma_min (global over all v).
CMIN = members of MIN with c = c_min.
d_i(u) = number of neighbours of u in S_i (v is in no S_i, so "P - v" is automatic).
A *home* of v is a part j with d_j(v) = r_j; the active component is the component of v in G[S_j + v].

Generalised statements (each is what the written proof actually uses; "strict" = the stated (3,3,2) shape with
"3-part" read as r_i >= 3 and "P3" read as a part with r_i = 2):

 L4(1) [MIN]  for every home j of v: the active component A is r_j-regular (K_{r_j+1}, or an odd cycle if r_j = 2).
 L1    [MIN]  for every home j and u in A - v: (u; S with S_j := S_j - u + v) is in MIN, its components differ from
              the old ones only by A - v -> A - u, G[A-v] ~ G[A-u], and c is unchanged.
 F6    [MIN]  y != v in S_a, b != a:  d_b(y) >= r_b  or  d_b(y) >= d_a(y).      (hypothesis counted: d_b(y) < r_b)
 L2    [MIN]  t a 2-part, d_t(v) = 2 with neighbours z, z'.  For each end z and y in S_a, a != t:
              q = d_{S_t - z}(y) + [v~y];  if q <= 1 then d_a(y) <= q.
              strict: v has a home b != t with r_b >= 3, and r_a >= 3.
 L3    [CMIN] t, z as in L2; y in S_a, a != t, y !~ v, d_a(y) = 2 with the two own-neighbours adjacent.  Then y does
              not have exactly two neighbours in S_t - z lying in different components of G[S_t - z].
              'sharp' = y has exactly two neighbours in S_t - z (the case the lemma speaks about).
 L4    [CMIN] x != v in S_b, d_b(x) = 2, the two adjacent; t != b a 2-part.  Then d_t(x) >= 2, and if = 2 the two lie
              in one component of G[S_t].   'sharp' = d_t(x) = 2.
 C4.1  [CMIN] t a 2-part, d_t(v) = 2, D = component of v in G[S_t + v]; x in a K3 component of a part b != t with
              j >= 1 neighbours on D and e in S_t - D.  Then j+e >= 3, (j,e) != (2,1), and if (j,e) = (1,2) the two
              off-D neighbours share a component of G[S_t - D].   (relaxed: d_b(x) = 2, own-neighbours adjacent)
 L5s   [MIN]  static form of Lemma 5: t a 2-part, N_{S_t}(v) = {z,z'}, z !~ z'; x in S_b, b != t, x ~ v,
              N_{S_t}(x) = {z,z'}.  Then for w in {z,z'}: d_{S_b - x}(w) >= min(r_b, d_b(x)+1).
              strict: x in a K3 component, r_b >= 3 (conclusion d_b(w) >= 4).
 ROT   [MIN]  j a home of v with A complete, x in A - v, t != j a 2-part, N_{S_t}(x) = the two ends of a path
              component C (>= 2 vertices) of G[S_t].  For y in C:
              (1) for i not in {j,t}: d_i(y) >= min(r_i, r_j);
              (2) d := d_{S_j - x}(y) >= r_j, or d = r_j - 1 and y ~ v (and y ~ all of A - v - x when r_j >= 3).
"""
import sys, subprocess, os, json, collections, itertools
import networkx as nx
HERE = os.path.dirname(os.path.abspath(__file__))
ENUM = os.path.join(HERE, 'enum')
pc = lambda m: bin(m).count('1')
def bits(m):
    while m:
        l = m & -m; yield l.bit_length() - 1; m ^= l

class Inst:
    def __init__(s, n, edges, r, name=''):
        s.n, s.edges, s.r, s.name = n, edges, tuple(r), name
        s.adj = [0] * n
        for a, b in edges: s.adj[a] |= 1 << b; s.adj[b] |= 1 << a
    def comps(s, mask):
        out = []
        while mask:
            l = mask & -mask; comp = l; fr = l
            while fr:
                nb = 0
                for u in bits(fr): nb |= s.adj[u]
                fr = nb & mask & ~comp; comp |= fr
            out.append(comp); mask &= ~comp
        return out
    def comp_of(s, u, mask):
        comp = 1 << u; fr = comp
        while fr:
            nb = 0
            for w in bits(fr): nb |= s.adj[w]
            fr = nb & mask & ~comp; comp |= fr
        return comp
    def sub(s, mask): 
        G = nx.Graph(); G.add_nodes_from(bits(mask))
        G.add_edges_from((a, b) for a, b in s.edges if mask >> a & 1 and mask >> b & 1); return G

def enum(inst, slack=0, tmp='/tmp/referee'):
    os.makedirs(tmp, exist_ok=True); fn = os.path.join(tmp, 'g_%d.txt' % os.getpid())
    with open(fn, 'w') as f:
        f.write('%d %d\n' % (inst.n, len(inst.edges))); [f.write('%d %d\n' % e) for e in inst.edges]
    out = subprocess.run([ENUM, fn, 'parts', str(slack)] + [str(x) for x in inst.r], capture_output=True, text=True).stdout
    lines = out.splitlines(); head = lines[0].split()
    if head[0] != 'S': raise ValueError(lines[0])
    info = dict(zip(head[1::2], map(int, head[2::2])))
    P = []
    for ln in lines[1:]:
        t = ln.split(); P.append((int(t[1]), int(t[2]), tuple(int(x) for x in t[3:])))
    return info, P

def info(n, edges, tmp='/tmp/referee'):
    os.makedirs(tmp, exist_ok=True); fn = os.path.join(tmp, 'g_%d.txt' % os.getpid())
    with open(fn, 'w') as f:
        f.write('%d %d\n' % (n, len(edges))); [f.write('%d %d\n' % e) for e in edges]
    t = subprocess.run([ENUM, fn, 'info'], capture_output=True, text=True).stdout.split()
    return dict(zip(t[0::2], map(int, t[1::2])))

STATS = ['L4(1)', 'L1', 'F6', 'L2', 'L2strict', 'L3', 'L3strict', 'L3sharp', 'L4', 'L4sharp', 'C4.1', 'C4.1relaxed',
         'L5s', 'L5sstrict', 'ROT1', 'ROT1strict', 'ROT2', 'ROT2strict']

def test(inst, P, treat_all_as_min=False, maxviol=3, only_nonCmin=False):
    """P: list of (v, sigma, masks) with sigma == sigma_min (unless control).  Returns (hyp counts, viol counts, examples, extra)."""
    r, adj, s = inst.r, inst.adj, len(inst.r)
    hyp = collections.Counter(); viol = collections.Counter(); ex = collections.defaultdict(list); extra = collections.Counter()
    def bad(key, **kw):
        viol[key] += 1
        if len(ex[key]) < maxviol: ex[key].append(kw)
    MINSET = set((v, S) for v, _, S in P)
    C = {}
    for v, _, S in P: C[(v, S)] = sum(len(inst.comps(m)) for m in S)
    cmin = min(C.values()); extra['MIN'] = len(P); extra['CMIN'] = sum(1 for x in C.values() if x == cmin); extra['c_min'] = cmin
    extra['c_max_in_MIN'] = max(C.values())
    two = [t for t in range(s) if r[t] == 2]
    for v, sig, S in P:
        isc = (C[(v, S)] == cmin) or treat_all_as_min
        if only_nonCmin and C[(v, S)] == cmin: continue
        part = {}
        for i, m in enumerate(S):
            for u in bits(m): part[u] = i
        d = lambda u, i: pc(adj[u] & S[i])
        homes = [j for j in range(s) if d(v, j) == r[j]]
        if not homes: extra['partitions_with_no_home'] += 1
        desc = dict(v=v, sigma=sig, parts=[sorted(bits(m)) for m in S])
        own2adj = {}                                    # y -> True if exactly two own-neighbours, adjacent
        k3comp = {}
        for y in part:
            nb = adj[y] & S[part[y]]
            if pc(nb) == 2:
                a, b = bits(nb); own2adj[y] = bool(adj[a] >> b & 1)
                k3comp[y] = own2adj[y] and inst.comp_of(y, S[part[y]]) == (nb | 1 << y)
            else: own2adj[y] = False; k3comp[y] = False
        # ---- L4(1), L1
        for j in homes:
            A = inst.comp_of(v, S[j] | 1 << v); hyp['L4(1)'] += 1
            reg = all(pc(adj[u] & A) == r[j] for u in bits(A))
            ok = reg and (pc(A) == r[j] + 1 or (r[j] == 2 and pc(A) % 2 == 1))
            if not ok: bad('L4(1)', j=j, A=sorted(bits(A)), **desc); continue
            if r[j] == 2 and pc(A) >= 5: extra['active_long_odd_cycle'] += 1
            if r[j] == 2 and pc(A) == 3: extra['active_triangle_in_2part'] += 1
            if r[j] >= 3: extra['active_K%d_in_%dpart' % (r[j] + 1, r[j])] += 1
            for u in bits(A & ~(1 << v)):
                hyp['L1'] += 1
                S2 = list(S); S2[j] = (S[j] & ~(1 << u)) | 1 << v; S2 = tuple(S2)
                inmin = (u, S2) in MINSET
                old = set(inst.comps(S[j])); new = set(inst.comps(S2[j]))
                Av, Au = A & ~(1 << v), A & ~(1 << u)
                same_rest = set(c for c in old if not c & Av) == set(c for c in new if not c & Au) and \
                            all(c & ~Av == 0 for c in old if c & Av) and all(c & ~Au == 0 for c in new if c & Au)
                iso = nx.is_isomorphic(inst.sub(Av), inst.sub(Au))
                ceq = inmin and C[(u, S2)] == C[(v, S)]
                if not (inmin and same_rest and iso and ceq):
                    bad('L1', j=j, u=u, inmin=inmin, same_rest=same_rest, iso=iso, c_equal=ceq, **desc)
        # ---- F6
        for y in part:
            a = part[y]; da = d(y, a)
            for b in range(s):
                if b == a: continue
                db = d(y, b)
                if db < r[b]:
                    hyp['F6'] += 1
                    if db < da: bad('F6', y=y, a=a, b=b, d_own=da, d_b=db, **desc)
        # ---- L2, L3, C4.1, L5s : v has exactly two neighbours in a 2-part t
        for t in two:
            nbt = adj[v] & S[t]
            if pc(nbt) != 2: continue
            z1, z2 = bits(nbt)
            xstrict = any(j != t and r[j] >= 3 for j in homes)
            D = inst.comp_of(v, S[t] | 1 << v)
            for z in (z1, z2):
                Stz = S[t] & ~(1 << z)
                compz = None
                for y in part:
                    a = part[y]
                    if a == t: continue
                    xy = adj[v] >> y & 1
                    nby = adj[y] & Stz
                    q = pc(nby) + xy
                    extra['L2 domain (x,t,z,y)'] += 1
                    if xstrict and r[a] >= 3:
                        extra['L2strict domain'] += 1
                        if d(y, a) >= 2: extra['L2strict domain with d_own(y)>=2 (lemma forces q>=2)'] += 1
                        if q == 2: extra['L2strict domain with q=2 (tight)'] += 1
                    if d(y, a) >= 2: extra['L2 domain with d_own(y)>=2 (lemma forces q>=2)'] += 1
                    if q <= 1:
                        hyp['L2'] += 1; st = xstrict and r[a] >= 3
                        if st: hyp['L2strict'] += 1
                        if d(y, a) > q:
                            bad('L2', x=v, t=t, z=z, y=y, q=q, d_own=d(y, a), **desc)
                            if st: bad('L2strict', x=v, t=t, z=z, y=y, q=q, d_own=d(y, a), **desc)
                    if isc and not xy and own2adj[y]:
                        hyp['L3'] += 1; st = xstrict and r[a] >= 3
                        if st: hyp['L3strict'] += 1
                        if pc(nby) == 2:
                            hyp['L3sharp'] += 1
                            u1, u2 = bits(nby)
                            if not inst.comp_of(u1, Stz) >> u2 & 1:
                                bad('L3', x=v, t=t, z=z, y=y, u=(u1, u2), **desc)
                                if st: bad('L3strict', x=v, t=t, z=z, y=y, u=(u1, u2), **desc)
            if isc:                                              # C4.1
                for x in part:
                    b = part[x]
                    if b == t or not own2adj[x]: continue
                    j_ = pc(adj[x] & D); offm = adj[x] & S[t] & ~D; e_ = pc(offm)
                    if j_ < 1: continue
                    okc = j_ + e_ >= 3 and (j_, e_) != (2, 1)
                    if okc and (j_, e_) == (1, 2):
                        u1, u2 = bits(offm); okc = bool(inst.comp_of(u1, S[t] & ~D) >> u2 & 1)
                    hyp['C4.1relaxed'] += 1
                    if not okc: bad('C4.1relaxed', x=x, t=t, je=(j_, e_), D=sorted(bits(D)), **desc)
                    if k3comp[x]:
                        hyp['C4.1'] += 1; extra['C4.1 (j,e)=%s' % ((j_, e_),)] += 1
                        if not okc: bad('C4.1', x=x, t=t, je=(j_, e_), D=sorted(bits(D)), **desc)
            if not adj[z1] >> z2 & 1:                            # L5 static
                for x in part:
                    b = part[x]
                    if b == t or not adj[v] >> x & 1 or adj[x] & S[t] != nbt: continue
                    hyp['L5s'] += 1; st = k3comp[x] and r[b] >= 3
                    if st: hyp['L5sstrict'] += 1
                    need = min(r[b], d(x, b) + 1)
                    for w in (z1, z2):
                        if pc(adj[w] & S[b] & ~(1 << x)) < need:
                            bad('L5s', y=v, x=x, t=t, w=w, **desc)
                            if st: bad('L5sstrict', y=v, x=x, t=t, w=w, **desc)
        # ---- ROT
        for j in homes:
            A = inst.comp_of(v, S[j] | 1 << v)
            if pc(A) != r[j] + 1 or any(pc(adj[u] & A) != r[j] for u in bits(A)): continue      # A must be complete
            for x in bits(A & ~(1 << v)):
                for t in two:
                    if t == j: continue
                    nbt = adj[x] & S[t]
                    if pc(nbt) != 2: continue
                    u1, u2 = bits(nbt); Cm = inst.comp_of(u1, S[t])
                    ispath = Cm >> u2 & 1 and pc(adj[u1] & Cm) == 1 and pc(adj[u2] & Cm) == 1 and \
                             all(pc(adj[w] & Cm) == 2 for w in bits(Cm & ~nbt))
                    if not ispath:
                        bad('L4(1)', note='K-mate x with two 2-part neighbours that are not the ends of a path component', x=x, t=t, **desc); continue
                    rest = A & ~(1 << v) & ~(1 << x)
                    for y in bits(Cm):
                        for i in range(s):
                            if i in (j, t): continue
                            hyp['ROT1'] += 1; st = r[i] >= 3 and r[j] >= 3
                            if st: hyp['ROT1strict'] += 1
                            if d(y, i) == min(r[i], r[j]): extra['ROT1 tight (equality)'] += 1
                            if d(y, i) < min(r[i], r[j]):
                                bad('ROT1', x=x, y=y, i=i, j=j, t=t, **desc)
                                if st: bad('ROT1strict', x=x, y=y, i=i, j=j, t=t, **desc)
                        dd = pc(adj[y] & S[j] & ~(1 << x))
                        hyp['ROT2'] += 1; st = r[j] >= 3
                        if st: hyp['ROT2strict'] += 1
                        okr = dd >= r[j] or (dd == r[j] - 1 and adj[y] >> v & 1 and (r[j] == 2 or adj[y] & rest == rest))
                        if dd == r[j] - 1: extra['ROT2 tie case'] += 1
                        if not okr:
                            bad('ROT2', x=x, y=y, j=j, t=t, d=dd, **desc)
                            if st: bad('ROT2strict', x=x, y=y, j=j, t=t, d=dd, **desc)
        # ---- L4 (one-for-one)
        if isc:
            for x in part:
                b = part[x]
                if not own2adj[x]: continue
                for t in two:
                    if t == b: continue
                    nb = adj[x] & S[t]; hyp['L4'] += 1
                    if pc(nb) <= 1: bad('L4', x=x, t=t, d_t=pc(nb), **desc)
                    elif pc(nb) == 2:
                        hyp['L4sharp'] += 1; u1, u2 = bits(nb)
                        if not inst.comp_of(u1, S[t]) >> u2 & 1: bad('L4', x=x, t=t, u=(u1, u2), **desc)
    return hyp, viol, ex, extra
