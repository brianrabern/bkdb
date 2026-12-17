#!/usr/bin/env python3
"""Move-sequence simulation on real critical graphs: tests the dynamic statements (Slot Lemma, Corollary 4.2 items 1-3,
plus Lemma 1's 'every partition of the sequence is (sigma,c)-minimum') on random maximal move sequences with the rule
'each vertex moves at most once'.  Start: a (sigma,c)-minimum partition (v; S) and a home j of v.
Move: u in the active component A (component of the special vertex in its home part), u unmoved, i != home with
d_{S_i}(u) = r_i; u goes to part i and becomes the special vertex with home i.
Slot: opened when the active component is an odd cycle D of a 2-part t and y in D leaves for a part with r >= 3;
Z = D - y.  Refill: the first later arrival x into part t whose two neighbours there lie in Z."""
import sys, random, collections, json
import run, check
from check import Inst, enum, bits, pc

def simulate(name, r, walks, seed, G=None):
    if G is None: G = dict((a, b) for a, b, _ in run.NAMED)[name]
    n = G.number_of_nodes(); edges = sorted(tuple(sorted(e)) for e in G.edges()); inst = Inst(n, edges, r, name); adj = inst.adj
    head, P = enum(inst); s = len(r)
    C = {(v, S): sum(len(inst.comps(m)) for m in S) for v, _, S in P}; cmin = min(C.values())
    CM = [(v, S) for (v, S), c in C.items() if c == cmin]; CMset = set(CM)
    starts = [(v, j, S) for v, S in CM for j in range(s) if pc(adj[v] & S[j]) == r[j]]
    rnd = random.Random(seed); st = collections.Counter(); viol = []
    if not starts: return st, viol
    for _ in range(walks):
        w, home, S = rnd.choice(starts); S = list(S); moved = set(); slots = []; t_now = 0
        while True:
            A = inst.comp_of(w, S[home] | 1 << w)
            opts = [(u, i) for u in bits(A) if u not in moved for i in range(s) if i != home and pc(adj[u] & S[i] & ~(1 << w)) == r[i]]
            # note: S[i] never contains w (w is special), mask is harmless
            if not opts: break
            u, i = rnd.choice(opts); t_now += 1; st['moves'] += 1
            # ----- slot opening
            if r[home] == 2 and r[i] >= 3 and pc(A) >= 3:
                zz = adj[u] & A
                slots.append(dict(y=u, t=home, Z=A & ~(1 << u), zz=zz, D=A, time=t_now, entered=0, parts_at_s=None, i=i, lenD=pc(A)))
                st['slots opened'] += 1
                if pc(A) >= 5: st['slots opened on long cycle'] += 1
            # ----- apply the move
            S[home] = (S[home] | 1 << w) & ~(1 << u)          # w back into its home part, u out
            for sl in slots:
                if sl['parts_at_s'] is None: sl['parts_at_s'] = None  # filled below
            w_old, home_old = w, home; w, home = u, i; moved.add(u)
            state = (w, tuple(S))
            st['states'] += 1
            if state not in CMset: viol.append(('L1: state not (sigma,c)-minimum', name, r, state)); st['L1 viol'] += 1
            if slots and slots[-1]['time'] == t_now and slots[-1]['parts_at_s'] is None:
                slots[-1]['parts_at_s'] = tuple(S)             # v-free partition just after y left (y special); 3-parts and P_t - y as at time s
            # ----- arrival of u into part i: refill / entered bookkeeping
            for sl in list(slots):
                if sl['time'] == t_now or sl['t'] != i: continue
                y = sl['y']; nb = adj[u] & S[i]
                # Z must still be a component of G[S_t]
                if inst.comp_of((sl['Z'] & -sl['Z']).bit_length() - 1, S[i]) != sl['Z']:
                    viol.append(('slot Z changed before refill', name, r, sl)); st['Z changed'] += 1
                if nb & sl['Z']:
                    # refill
                    st['refills'] += 1; x = u; slots.remove(sl)
                    if nb != sl['zz']: viol.append(('refill not at z,z\'', name, r, x, sl)); st['refill not at ends'] += 1
                    xy = adj[x] >> y & 1; W = pc(adj[y] & sl['entered'])
                    st['refill x~y' if xy else 'refill x!~y'] += 1
                    if sl['time'] == t_now - 1: st['refill at once (t = s+1)'] += 1
                    if not (xy or W >= 2):
                        viol.append(('SLOT LEMMA', name, r, dict(x=x, y=y, W=W, slot={k: (sorted(bits(v_)) if k in ('Z', 'zz', 'D', 'entered') else v_) for k, v_ in sl.items() if k != 'parts_at_s'})))
                        st['Slot viol'] += 1
                    if not xy and W >= 2: st['refill via E2 (x!~y, >=2 entries next to y)'] += 1
                    # Corollary 4.2 (|D| >= 5), statements about time s
                    if sl['lenD'] >= 5:
                        st['refills of long-cycle slots'] += 1
                        Ss = sl['parts_at_s']; b = next(q for q in range(s) if Ss[q] >> x & 1)
                        own = adj[x] & Ss[b]
                        k_clique = inst.comp_of(x, Ss[b]) == (own | 1 << x) and pc(own) == r[b] - 1 and all(pc(adj[a] & own) == r[b] - 2 for a in bits(own))
                        if not k_clique: viol.append(('C4.2(1): x not in a K_r club at time s', name, r, x, sl)); st['C4.2(1) viol'] += 1
                        onD = adj[x] & sl['D']
                        typ = 'A' if onD == sl['zz'] else ('B' if onD == sl['zz'] | 1 << y else None)
                        st['type ' + str(typ)] += 1
                        if typ is None: viol.append(('C4.2(2): neither type A nor B', name, r, x, sl)); st['C4.2(2) viol'] += 1
                        offD = adj[x] & Ss[sl['t']] & ~sl['D']          # P_t at time s minus D (Ss[t] = P_t - y)
                        if typ == 'A' and r[b] == 3 and pc(offD) < 2: viol.append(('C4.2(2): type A with < 2 off-D neighbours', name, r, x, sl)); st['C4.2(2) viol'] += 1
                        if adj[x] & sl['entered']: viol.append(('C4.2(3): a neighbour of x entered P_t between s and t', name, r, x, sl)); st['C4.2(3) viol'] += 1
                        if offD & S[i] & ~(1 << x): viol.append(('C4.2(3): an old P_t-neighbour of x is still in P_t at t', name, r, x, sl)); st['C4.2(3) viol'] += 1
                else:
                    sl['entered'] |= 1 << u
        st['walks'] += 1
    return st, viol

if __name__ == '__main__':
    todo = [('K9', (3,3,2)), ('C5vK3', (3,2)), ('C7vK3', (3,2)), ('C5[22223]', (3,2)), ('C5[32323]', (3,2,1)), ('C5[K3]', (3,2,2)),
            ('C5vC5vK3', (3,3,2)), ('C7vC5vK3', (3,3,2)), ('C5[22223]vK3', (3,3,2)), ('C5[22223]vC5', (3,3,2)), ('C5[43433]', (3,3,2)),
            ('C5vK6', (3,3,2)), ('C5vC5vK1', (3,2,1)), ('C7vC5vK1', (3,2,1)), ('MoservK5', (3,3,2)), ('GrotzschvK5', (3,3,2)), ('C5[22221]vK4', (3,3,2))]
    walks = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    TOT = collections.Counter(); allv = []
    if len(sys.argv) > 2 and sys.argv[2] == 'struct':
        seed = int(sys.argv[3]); count = int(sys.argv[4]); ninst = 0
        for name, G, chi in run.gen_struct(seed, count):
            for rv in run.rvecs(chi - 1, 3):
                if max(rv) < 3: continue
                st, viol = simulate(name, rv, walks, 5, G); TOT.update(st); allv += viol; ninst += 1
                if st['refills of long-cycle slots'] or st['refill x!~y']: print('%-14s r=%s  %s' % (name, rv, dict(sorted(st.items()))))
        print('struct instances', ninst); todo = []
    for name, r in todo:
        st, viol = simulate(name, r, walks, 5); TOT.update(st); allv += viol
        print('%-14s r=%s  %s' % (name, r, dict(sorted(st.items())))); sys.stdout.flush()
    print('TOTAL', dict(sorted(TOT.items())))
    print('violations:', len(allv))
    for v in allv[:10]: print('  ', v)
