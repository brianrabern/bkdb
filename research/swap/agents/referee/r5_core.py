#!/usr/bin/env python3
"""Referee round 5, core (independent of check.py / enum*.cpp / hist.py).
Enumerates ALL admissible partitions (v; P_0, ..., P_{s-1}) of G - v with chi(G[P_j]) <= r_j, the LAST part being the
designated 2-part ("P3"), keeps those with |P3| maximum and then sigma minimum ("size-first", Pi-minimum without the
component count), by plain subset enumeration over numpy tables of k-colourability of every vertex subset.
Static tests on every such partition:
  PIN   v has exactly r_j neighbours in P_j  ->  component of v in G[P_j + v] is K_{r_j+1} (r_j != 2) / an odd cycle (r_j = 2)
  L5A   v has exactly r_j + 1 neighbours in P_j -> some component T of G[P_j] has >= r_j of them and T + v not r_j-colourable;
        corollary: two neighbours in different K_{r_j} components -> v joined to one of the two
  G     Lemma G (CANONICAL section 3) in general form: D = cycle of v in P3 + v, |D| >= 5, e in D, e !~ v, n in P_j, n ~ e,
        d_{P_j}(n) = r_j - 1, d_{P_j}(e) <= r_j   ->   |N(n) & (P3 - e)| >= 2
  G4    d_{P_j}(e) = r_j + 1 and (P_j - n) + e r_j-colourable -> |N(n) & (P3 - e)| >= 1
  D3    Proposition D steps 3-4, static form (only r = (3,3,2)): v = n in a K4 of P_j + n, a second K4 vertex np, both with
        P3-neighbours exactly the two ends e, x of one path component with >= 4 vertices.  Then k = |N(e) & (P_j - np)| >= 3
        and k1 = |N(e) & P_other| >= 3; if k = 3 and (P_j - np) + e is 3-colourable the tie partition Q is Pi-minimum.
"""
import sys, itertools, collections
import numpy as np
import networkx as nx

def bits(m):
    while m:
        b = m & -m; yield b.bit_length() - 1; m ^= b
pc = lambda m: bin(m).count('1')

class Inst:
    def __init__(self, G, r, name=''):
        G = nx.convert_node_labels_to_integers(G); self.G = G; self.n = n = G.number_of_nodes(); self.r = tuple(r); self.name = name
        assert self.r[-1] == 2
        self.adj = [sum(1 << u for u in G[v]) for v in range(n)]; self.deg = [pc(a) for a in self.adj]
        N = 1 << n; ar = np.arange(N, dtype=np.int64); self.ar = ar
        indep = np.ones(N, dtype=bool); ec = np.zeros(N, dtype=np.int16); popc = np.zeros(N, dtype=np.int8)
        for b in range(n):
            idx = ar[:1 << b]; k = np.zeros(1 << b, dtype=np.int16); a = self.adj[b]
            for u in bits(a & ((1 << b) - 1)): k += ((idx >> u) & 1).astype(np.int16)
            indep[1 << b: 2 << b] = indep[:1 << b] & (k == 0)
            ec[1 << b: 2 << b] = ec[:1 << b] + k
            popc[1 << b: 2 << b] = popc[:1 << b] + 1
        self.ec = ec; self.popc = popc
        mis = [sum(1 << u for u in c) for c in nx.find_cliques(nx.complement(G))]
        col = {0: (ar == 0), 1: indep}
        for k in range(2, sum(self.r) + 2):
            c = np.zeros(N, dtype=bool)
            for I in mis: c |= col[k - 1][ar & ~I]
            col[k] = c
        self.col = col
        self.chi = next(k for k in sorted(col) if col[k][N - 1]) if any(col[k][N - 1] for k in col) else None
    def vertex_critical(self):
        k = sum(self.r) + 1; N = (1 << self.n) - 1
        return (not self.col[k - 1][N]) and all(self.col[k - 1][N ^ (1 << v)] for v in range(self.n))
    def comp_of(self, x, mask):
        c = 1 << x; f = c
        while f:
            nf = 0
            for u in bits(f): nf |= self.adj[u]
            f = nf & mask & ~c; c |= f
        return c
    def comps(self, mask):
        out = []
        while mask:
            c = self.comp_of((mask & -mask).bit_length() - 1, mask); out.append(c); mask &= ~c
        return out
    def submasks(self, rest, cache={}):
        key = (self.n, rest)
        if key not in cache:
            pos = list(bits(rest)); k = len(pos); a = np.arange(1 << k, dtype=np.int64); out = np.zeros(1 << k, dtype=np.int64)
            for j, p in enumerate(pos): out |= ((a >> j) & 1) << p
            if len(cache) > 4000: cache.clear()
            cache[key] = out
        return cache[key]
    def enum(self):
        """returns (M, sigma_min, list of (v, parts tuple)), all labelled size-first partitions; parts[-1] = P3"""
        n, r, col, ec = self.n, self.r, self.col, self.ec; ALL = (1 << n) - 1; s = len(r)
        bipm = np.nonzero(col[2])[0]; sizes = self.popc[bipm]
        def splits(rest, rs):                     # all ways to split `rest` into len(rs) labelled parts, part i rs[i]-colourable
            if len(rs) == 1: return [(rest,)] if col[rs[0]][rest] else []
            sub = self.submasks(rest); out = []
            if len(rs) == 2:
                ok = col[rs[0]][sub] & col[rs[1]][rest ^ sub]
                return [(int(a), rest ^ int(a)) for a in sub[ok]]
            for a in sub[col[rs[0]][sub]]:
                for t in splits(rest ^ int(a), rs[1:]): out.append((int(a),) + t)
            return out
        for M in range(int(sizes.max()), -1, -1):
            found = []
            for B in bipm[sizes == M]:
                B = int(B)
                for v in bits(ALL & ~B):
                    for t in splits(ALL & ~B & ~(1 << v), r[:-1]): found.append((v, t + (B,)))
            if found: break
        sig = [sum(int(ec[m]) for m in P) for v, P in found]; smin = min(sig)
        self.M = M; self.smin = smin; self.n_maxsize = len(found)
        self.nonmin = [found[i] for i in range(len(found)) if sig[i] != smin]
        return M, smin, [found[i] for i in range(len(found)) if sig[i] == smin]

def is_odd_cycle(inst, c):
    return pc(c) % 2 == 1 and pc(c) >= 3 and all(pc(inst.adj[u] & c) == 2 for u in bits(c))
def is_clique(inst, c):
    return all(pc(inst.adj[u] & c) == pc(c) - 1 for u in bits(c))

def static_tests(inst, PI, K, viol, PISET=None):
    adj, r, col = inst.adj, inst.r, inst.col; s = len(r); t = s - 1
    PISET = PISET if PISET is not None else set(PI)
    for v, P in PI:
        K['partitions'] += 1; S3 = P[t]
        for j in range(s):
            nb = adj[v] & P[j]; d = pc(nb)
            if d < r[j]: K['FATAL v colourable'] += 1; viol.append(('colourable', inst.name, v, P))
            if d == r[j]:
                A = inst.comp_of(v, P[j] | 1 << v); K['PIN tests r=%d' % r[j]] += 1
                good = is_odd_cycle(inst, A) if r[j] == 2 else (pc(A) == r[j] + 1 and is_clique(inst, A))
                if not good: K['PIN VIOL'] += 1; viol.append(('PIN', inst.name, r, v, j, P))
            if d == r[j] + 1 and j != t:
                K['L5A tests'] += 1; cs = [c for c in inst.comps(P[j]) if c & nb]
                if not any(pc(c & nb) >= r[j] and not col[r[j]][c | 1 << v] for c in cs): K['L5A VIOL'] += 1; viol.append(('L5A', inst.name, r, v, j, P))
                kc = [c for c in cs if pc(c) == r[j] and is_clique(inst, c)]
                for c1, c2 in itertools.combinations(kc, 2):
                    K['L5A corollary tests'] += 1
                    if (c1 & ~adj[v]) and (c2 & ~adj[v]): K['L5A corollary VIOL'] += 1; viol.append(('L5Acor', inst.name, r, v, j, P))
        # Lemma G
        if pc(adj[v] & S3) == 2:
            D = inst.comp_of(v, S3 | 1 << v)
            if pc(D) >= 5 and is_odd_cycle(inst, D):
                K['partitions with active cycle >= 5 (v = a)'] += 1
                for e in bits(D & ~adj[v] & ~(1 << v)):
                    for j in range(s - 1):
                        de = pc(adj[e] & P[j])
                        for nn in bits(adj[e] & P[j]):
                            dn = pc(adj[nn] & P[j]); q = pc(adj[nn] & S3 & ~(1 << e))
                            if dn == r[j] - 1 and de <= r[j]:
                                K['G tests r_j=%d' % r[j]] += 1
                                if q == 2: K['G tight (exactly 2)'] += 1
                                if q < 2: K['G VIOL'] += 1; viol.append(('G', inst.name, r, dict(a=v, e=e, n=nn, j=j, P=P)))
                            if dn == r[j] - 1 and de == r[j] + 1 and col[r[j]][(P[j] & ~(1 << nn)) | 1 << e]:
                                K['G4 tests'] += 1
                                if q == 1: K['G4 tight (exactly 1)'] += 1
                                if q < 1: K['G4 VIOL'] += 1; viol.append(('G4', inst.name, r, dict(a=v, e=e, n=nn, j=j, P=P)))
                            if dn == r[j] - 1 and de > r[j] and q < 2: K['G control: d_j(e) > r_j and n has < 2 (lemma silent)'] += 1
        # Proposition D steps 3-4 (static)
        if r == (3, 3, 2):
            for j in (0, 1):
                if pc(adj[v] & P[j]) != 3 or pc(adj[v] & S3) != 2: continue
                A = inst.comp_of(v, P[j] | 1 << v); ends = adj[v] & S3
                Lam = inst.comp_of((ends & -ends).bit_length() - 1, S3)
                if ends & ~Lam or pc(Lam) < 4: continue
                for np_ in bits(A & ~(1 << v)):
                    if adj[np_] & S3 != ends: continue
                    K['D3 hypotheses (two K4 vertices bound to one long path)'] += 1
                    for e in bits(ends):
                        x = (ends ^ (1 << e)).bit_length() - 1
                        k = pc(adj[e] & P[j] & ~(1 << np_)); k1 = pc(adj[e] & P[1 - j]); K['D3 tests'] += 1
                        K['D3 (k,k1)=(%d,%d) deg e=%d' % (k, k1, inst.deg[e])] += 1
                        if k < 3 or k1 < 3: K['D3 VIOL'] += 1; viol.append(('D3', inst.name, dict(n=v, np=np_, e=e, x=x, k=k, k1=k1, P=P)))
                        newj = (P[j] & ~(1 << np_)) | 1 << e
                        if k == 3 and col[3][newj]:
                            Q = [0, 0, 0]; Q[j] = newj; Q[1 - j] = P[1 - j]; Q[2] = (S3 & ~(1 << e) & ~(1 << x)) | 1 << v | 1 << np_
                            K['D3 tie partitions Q'] += 1
                            if (x, tuple(Q)) not in PISET: K['D3 tie Q not Pi-minimum VIOL'] += 1; viol.append(('D3Q', inst.name, dict(n=v, np=np_, e=e, x=x, P=P)))
                            else:
                                prof = tuple(pc(adj[x] & m) for m in Q); K['D3 tie: profile of x in Q = %s' % (prof,)] += 1
