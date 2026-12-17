#!/usr/bin/env python3
"""Proof-step checker (no minimality involved).  For random graphs with random 3-part assignments r = (3,3,2) that are
admissible, find every tuple satisfying the LOCAL premises a proof uses, build the proof's new partition explicitly and
verify by brute force: (i) admissible, (ii) sigma' - sigma equals the proof's formula, (iii) c' - c equals the proof's
claim (where the proof makes one).  A mismatch here would be an error in the written proof."""
import random, itertools, collections, sys
R = (3, 3, 2)
def colourable(adj, S, k):
    S = list(S)
    def rec(i, col):
        if i == len(S): return True
        used = {col[u] for u in adj[S[i]] if u in col}
        for c in range(k):
            if c not in used:
                col[S[i]] = c
                if rec(i + 1, col): return True
                del col[S[i]]
        return False
    return rec(0, {})
def comps(adj, S):
    S = set(S); out = []
    while S:
        u = S.pop(); comp = {u}; st = [u]
        while st:
            w = st.pop()
            for t in adj[w]:
                if t in S: S.discard(t); comp.add(t); st.append(t)
        out.append(frozenset(comp))
    return out
def sigma(adj, parts): return sum(sum(1 for u in p for w in adj[u] if w in p) // 2 for p in parts)
def ncomp(adj, parts): return sum(len(comps(adj, p)) for p in parts)
def admissible(adj, parts): return all(colourable(adj, p, R[i]) for i, p in enumerate(parts))
cnt = collections.Counter(); bad = collections.Counter(); first = {}
def record(key, ok, **kw):
    cnt[key] += 1
    if not ok:
        bad[key] += 1
        if key not in first: first[key] = kw
def run(seed, trials, plant):
    rnd = random.Random(seed)
    for _ in range(trials):
        n = rnd.randint(9, 13); p = rnd.uniform(0.2, 0.5)
        adj = {u: set() for u in range(n)}
        for a, b in itertools.combinations(range(n), 2):
            if rnd.random() < p: adj[a].add(b); adj[b].add(a)
        v = 0; part = {u: rnd.choice([0, 0, 1, 1, 2, 2, 2]) for u in range(1, n)}
        if plant:                                   # plant a type-B twin pair: special y = v, x in part 1, z, z' in part 2
            others = list(range(1, n)); rnd.shuffle(others); x, z, z2 = others[:3]
            part[x] = 1; part[z] = 2; part[z2] = 2
            def setedge(a, b, on):
                (adj[a].add if on else adj[a].discard)(b); (adj[b].add if on else adj[b].discard)(a)
            for a, b in [(x, v), (x, z), (x, z2), (v, z), (v, z2)]: setedge(a, b, True)
            setedge(z, z2, False)
            for u in others[3:]:
                if part[u] == 2: setedge(u, x, False); setedge(u, v, False)
        parts = [frozenset(u for u in part if part[u] == i) for i in range(3)]
        if not admissible(adj, parts): continue
        s0 = sigma(adj, parts); c0 = ncomp(adj, parts)
        d = lambda u, S: len(adj[u] & S)
        P3 = parts[2]
        def newparts(special_out, moves):           # moves: {vertex: new part}; special_out: vertex leaving its part to become special (or None)
            np_ = [set(p) for p in parts]
            for u, i in moves.items():
                for q in np_: q.discard(u)
            if special_out is not None:
                for q in np_: q.discard(special_out)
            for u, i in moves.items(): np_[i].add(u)
            return [frozenset(q) for q in np_]
        own2adj = {}
        for y in part:
            nb = adj[y] & parts[part[y]]
            own2adj[y] = len(nb) == 2 and (lambda a, b: b in adj[a])(*nb)
        # ---------- Lemma 2 / Lemma 3: x = v special, exactly two P3-neighbours, d_P3(z) = 1
        nb3 = adj[v] & P3
        if len(nb3) == 2:
            for z in nb3:
                if d(z, P3) != 1: continue
                (z2,) = nb3 - {z}
                for y in part:
                    if part[y] == 2: continue
                    ny = adj[y] & (P3 - {z}); q = len(ny) + (v in adj[y])
                    np_ = newparts(z, {v: 2, y: 2}); ok_adm = admissible(adj, np_)
                    if q <= 1:
                        record('L2 admissible', ok_adm, adj=adj, parts=parts, x=v, z=z, y=y)
                        record('L2 sigma', sigma(adj, np_) - s0 == q - d(y, parts[part[y]]), adj=adj, parts=parts, x=v, z=z, y=y)
                    if v not in adj[y] and own2adj[y] and len(ny) == 2:
                        u1, u2 = ny; cz = comps(adj, P3 - {z})
                        if not any(u1 in c and u2 in c for c in cz):
                            record('L3 admissible', ok_adm, adj=adj, parts=parts, x=v, z=z, y=y)
                            record('L3 sigma tie', sigma(adj, np_) == s0, adj=adj, parts=parts, x=v, z=z, y=y)
                            record('L3 c drops by 1', ncomp(adj, np_) == c0 - 1, adj=adj, parts=parts, x=v, z=z, y=y)
        # ---------- Lemma 4: x != v with two adjacent own-neighbours, moved into the 2-part
        for x in part:
            if part[x] == 2 or not own2adj[x]: continue
            nx_ = adj[x] & P3; np_ = newparts(None, {x: 2})
            if len(nx_) <= 1:
                record('L4 admissible (<=1 nbr)', admissible(adj, np_), adj=adj, parts=parts, x=x)
                record('L4 sigma drops', sigma(adj, np_) - s0 == len(nx_) - 2, adj=adj, parts=parts, x=x)
            elif len(nx_) == 2:
                u1, u2 = nx_
                if not any(u1 in c and u2 in c for c in comps(adj, P3)):
                    record('L4 admissible (2 nbrs, different comps)', admissible(adj, np_), adj=adj, parts=parts, x=x)
                    record('L4 sigma tie', sigma(adj, np_) == s0, adj=adj, parts=parts, x=x)
                    record('L4 c drops by 1', ncomp(adj, np_) == c0 - 1, adj=adj, parts=parts, x=x)
        # ---------- Lemma 5: y = v special; x ~ y in part b; N_P3(x) = N_P3(y) = {z,z'}; z !~ z'; d_P3(z) = d_P3(z') = 1; d_b(x) = 2
        if len(nb3) == 2:
            z, z2 = nb3
            if z2 not in adj[z] and d(z, P3) == 1 and d(z2, P3) == 1:
                for x in adj[v]:
                    if x not in part or part[x] == 2 or adj[x] & P3 != nb3: continue
                    b = part[x]
                    if d(x, parts[b]) != 2: continue
                    for zin, zact in ((z2, z), (z, z2)):          # zin goes to P_b - x, zact becomes special
                        dz = len(adj[zin] & (parts[b] - {x}))
                        if dz > 2: continue
                        np_ = newparts(zact, {x: 2, v: 2, zin: b})
                        record('L5 admissible', admissible(adj, np_), adj=adj, parts=parts, y=v, x=x, zin=zin)
                        record('L5 sigma', sigma(adj, np_) - s0 == (-2 + 1) + (-2 + dz), adj=adj, parts=parts, y=v, x=x, zin=zin)
                        record('L5 K2 component', frozenset({x, v}) in comps(adj, np_[2]), adj=adj, parts=parts, y=v, x=x, zin=zin)
        # ---------- Rotation: v special with home j (exactly 3 nbrs, K4 with them), x in X - v, x's P3-nbrs = ends of a path component
        for j in (0, 1):
            Xr = adj[v] & parts[j]
            if len(Xr) != 3 or any(not (Xr - {a}) <= adj[a] for a in Xr): continue
            if frozenset(Xr) not in comps(adj, parts[j]): continue
            for x in Xr:
                nx_ = adj[x] & P3
                if len(nx_) != 2: continue
                u1, u2 = nx_; C = next(c for c in comps(adj, P3) if u1 in c)
                if u2 not in C or d(u1, C) != 1 or d(u2, C) != 1 or any(d(w, C) != 2 for w in C - nx_): continue
                i = 1 - j
                for y in C:
                    if d(y, parts[i]) <= 2:                    # (1): x -> P3, y -> other 3-part
                        np_ = newparts(None, {x: 2, y: i})
                        record('ROT(1) admissible', admissible(adj, np_), adj=adj, parts=parts, v=v, x=x, y=y)
                        record('ROT(1) sigma', sigma(adj, np_) - s0 == d(y, parts[i]) - 2, adj=adj, parts=parts, v=v, x=x, y=y)
                        record('ROT(1) v has 2 nbrs at home', len(adj[v] & np_[j]) == 2, adj=adj, parts=parts, v=v, x=x, y=y)
                    dd = len(adj[y] & (parts[j] - {x}))
                    if dd <= 2:                                # (2): x -> P3, y -> x's part
                        np_ = newparts(None, {x: 2, y: j})
                        record('ROT(2) admissible', admissible(adj, np_), adj=adj, parts=parts, v=v, x=x, y=y)
                        record('ROT(2) sigma', sigma(adj, np_) - s0 == dd - 2, adj=adj, parts=parts, v=v, x=x, y=y)
                        record('ROT(2) v nbrs at home = 2 + [v~y]', len(adj[v] & np_[j]) == 2 + (y in adj[v]), adj=adj, parts=parts, v=v, x=x, y=y)
if __name__ == '__main__':
    T = int(sys.argv[1]) if len(sys.argv) > 1 else 30000
    run(11, T, False); run(12, T, True)
    for k in sorted(cnt): print('%-45s instances %-7d mismatches %d' % (k, cnt[k], bad[k]))
    for k, kw in first.items(): print('FIRST MISMATCH', k, {a: (dict((u, sorted(w)) for u, w in b.items()) if a == 'adj' else ([sorted(p) for p in b] if a == 'parts' else b)) for a, b in kw.items()})
