#!/usr/bin/env python3
"""Round 2 dynamics: random maximal move sequences (each vertex moves at most once) from Pi_t-minimum starts
(|S_t| max, then sigma, then c).  Checks, for the 2-part t:
  inv   every state is again in PiC (move-invariance of sizes, sigma, c)
  C3    every entry into part t closes an odd cycle with ONE path component (no merge); every exit leaves one path (no split)
  C2    every refill (x enters the leftover Z = D - y of an earlier exit y from part t): x ~ y, or y has two neighbours
        that entered part t after y left and lie, just before x enters, in one component of G[S_t] on opposite sides
  C4    the FIRST refill of each sequence has x ~ y
Usage: python3 dynamics2.py WALKS [struct SEED COUNT WALKS2]   (also runs the same walks from plain (sigma,c)-minimum starts for comparison)"""
import sys, random, collections
import run, check, run2
from check import Inst, enum, bits, pc
from check2 import two_colour

def simulate(inst, starts, SET, t, walks, seed, tag):
    adj, r, s = inst.adj, inst.r, len(inst.r); rnd = random.Random(seed); st = collections.Counter(); viol = []
    if not starts: return st, viol
    for _ in range(walks):
        w, home, S = rnd.choice(starts); S = list(S); moved = set(); slot = {}; t_now = 0; nref = 0; entered_log = []
        while True:
            A = inst.comp_of(w, S[home] | 1 << w)
            opts = [(u, i) for u in bits(A) if u not in moved for i in range(s) if i != home and pc(adj[u] & S[i]) == r[i]]
            if not opts: break
            u, i = rnd.choice(opts); t_now += 1; st['moves'] += 1
            if home == t:                                            # exit from the active cycle of part t: a leftover is created
                Z = A & ~(1 << u)
                if len(inst.comps(Z)) != 1: st['C3 viol'] += 1; viol.append(('C3 split', inst.name, r, sorted(bits(A)), u))
                slot[Z] = dict(y=u, zz=adj[u] & A, time=t_now, lenD=pc(A)); st['exits from t'] += 1
            if i == t:                                               # entry into part t (S[t] is the part just before the entry)
                nb = adj[u] & S[t]; comp = inst.comp_of((nb & -nb).bit_length() - 1, S[t]); st['entries into t'] += 1
                if nb & ~comp or pc(comp) % 2 or any(pc(adj[q] & comp) > 2 for q in bits(comp)):
                    st['C3 viol'] += 1; viol.append(('C3 merge / not an odd cycle', inst.name, r, u, sorted(bits(nb))))
                if comp in slot:                                     # refill
                    sl = slot.pop(comp); y = sl['y']; nref += 1; st['refills'] += 1
                    if nb != sl['zz']: st['refill not at z,z\''] += 1; viol.append(('refill not at ends', inst.name, r, u, sl))
                    xy = adj[u] >> y & 1
                    W = adj[y] & S[t] & ~comp
                    late = [q for (q, tq) in entered_log if tq > sl['time'] and W >> q & 1]
                    if W & ~sum(1 << q for q in late): st['W not all late'] += 1; viol.append(('C2 proof: a t-neighbour of y outside Z did not enter after s', inst.name, r, u, y))
                    col = two_colour(inst, S[t]); alt = False
                    for a in range(len(late)):
                        for b in range(a + 1, len(late)):
                            if col[late[a]][0] == col[late[b]][0] and col[late[a]][1] != col[late[b]][1]: alt = True
                    st['refill x~y' if xy else 'refill x!~y'] += 1
                    if not xy: st['refill x!~y, C2 alternative holds' if alt else 'refill x!~y, C2 alternative FAILS'] += 1
                    if sl['lenD'] >= 5: st['refills on a cycle of length >= 5'] += 1
                    if not (xy or alt):
                        st['C2 viol'] += 1; viol.append(('C2', tag, inst.name, r, dict(x=u, y=y, parts=[sorted(bits(m)) for m in S], special=w, late=late, slot_time=sl['time'], now=t_now)))
                    if nref == 1:
                        st['sequences with a first refill'] += 1
                        if sl['lenD'] >= 5: st['first refill on a cycle of length >= 5'] += 1
                        if not xy: st['C4 viol (first refill x!~y)'] += 1; viol.append(('C4', tag, inst.name, r, dict(x=u, y=y, parts=[sorted(bits(m)) for m in S], special=w)))
                entered_log.append((u, t_now))
            S[home] = (S[home] | 1 << w) & ~(1 << u); w, home = u, i; moved.add(u)
            st['states'] += 1
            if (w, tuple(S)) not in SET: st['inv viol'] += 1; viol.append(('state left the start class', tag, inst.name, r))
        st['walks'] += 1
    return st, viol

def do(name, G, r, walks, TOT, allv, verbose):
    n = G.number_of_nodes(); edges = sorted(tuple(sorted(e)) for e in G.edges())
    inf = check.info(n, edges)
    if not inf['vertex_critical'] or inf['chi'] != sum(r) + 1 or 2 not in r: return
    inst = Inst(n, edges, r, name); t = list(r).index(2); s = len(r)
    for tag, P in (('Pi', run2.enum2(inst, t)[2]), ('sigma', enum(inst)[1])):
        C = {(v, S): sum(len(inst.comps(m)) for m in S) for v, _, S in P}; cmin = min(C.values())
        SET = set(k for k, c in C.items() if c == cmin)
        starts = [(v, j, S) for v, S in SET for j in range(s) if pc(inst.adj[v] & S[j]) == r[j]]
        st, viol = simulate(inst, starts, SET, t, walks, 7, tag); TOT[tag].update(st); allv += viol
        if verbose: print('%-14s r=%-5s %-5s %s' % (name, ''.join(map(str, r)), tag, dict(sorted(st.items())))); sys.stdout.flush()

if __name__ == '__main__':
    walks = int(sys.argv[1]); TOT = {'Pi': collections.Counter(), 'sigma': collections.Counter()}; allv = []
    if len(sys.argv) > 2 and sys.argv[2] == 'struct':
        for name, G, chi in run.gen_struct(int(sys.argv[3]), int(sys.argv[4])):
            for rv in run.rvecs(chi - 1, 3):
                if max(rv) >= 3: do(name, G, rv, walks, TOT, allv, False)
    else:
        for name, G, rs in run.NAMED:
            for r in rs: do(name, G, r, walks, TOT, allv, True)
    for tag in ('Pi', 'sigma'): print('TOTAL from %s-minimum starts: %s' % (tag, dict(sorted(TOT[tag].items()))))
    print('violations:', len(allv))
    for v in allv[:12]: print('  ', v)
