#!/usr/bin/env python3
"""
Stage 1: independent enumeration of the club-local cases of K2X.md section 1.

Method: an abstract simulation of the "listed events" of a move sequence, not a hand list.

Objects
  Z = {a, b}        the K2 component of P3.
  X  (part 0)       the club of the first entrant e1.
  Y  (part 1)       the (unique) club of part 1 that sends an entrant (Mates argument:
                    all entrants from one 3-part are K4-mates, so one club per part).
Listed events
  activation of X or Y by an arrival v, after which the K4 sends an unmoved member u
     - into Z (an entry; then the triangle sends its unmoved vertex: first exit is called a,
       second b; the exit goes to club X, to club Y, or 'away' to part 0 / part 1),
     - to the other listed club (a 3-part move, the next listed event is that club's
       activation with v = u),
     - 'away' (any other club of the other 3-part, or another component of P3).
  The arrival v is: the vertex the previous listed event just sent here, or an anonymous
  vertex (it comes from an active component that is not listed, or it is the special vertex
  of the first partition, which the start convention declares moved).
Rules used (each is an order-of-events fact, nothing structural)
  * a vertex moves at most once; arrivals never move again; only unmoved members are sent;
  * every activation of a club adds one moved member, so a club with k activations has
    4-k unmoved members in its K4; a fourth activation of a 3-part club before the third
    entry would be an earlier bad event (LEMMA9_AUDIT.md section 3), so k <= 3;
  * the first entrant comes from X; the history stops at the third entry;
  * 000 (one club sends all three) is excluded (LEMMA9_AUDIT.md, second corollary);
  * D4 (LEMMA9_AUDIT.md): a club that has sent the first two entrants is never active again.

From every complete history the program reads off
  pattern  I (R R S), II (R S R), III (S R R)   (R = the club that sends two entrants)
  j        number of activations of R after its first send, up to and including the second
  roles    R at m1 = {e, e', g1, g2}  with g1 := the arrival that made R active at m1
           R at m2 = {e', ...} with the arrivals after m1 called w1 (, w2) in order
           S at ms = {e'', s1, s2, s3} (unordered)
  coincidences  which of g1, g2, w1, w2 is a, b or a member of S at ms; whether a, b are in S
                at ms (a member of S that is also a role of R is recorded on the R side).
  exits    part of a, part of b.
A *case* is the tuple (pattern, j, exit a, exit b, set of coincidences).
"""
import sys, json, collections

sys.setrecursionlimit(10000)


class Club:
    def __init__(self, name, part):
        self.name, self.part = name, part
        self.members = [(name + 'o%d' % i, False) for i in (1, 2, 3)]   # (vertex, moved)
        self.act = 0          # activations so far
        self.sent_entries = 0

    def copy(self):
        c = Club.__new__(Club)
        c.name, c.part, c.members, c.act, c.sent_entries = self.name, self.part, list(self.members), self.act, self.sent_entries
        return c


def histories():
    """yield complete histories as lists of event records."""
    out = []

    def rec(X, Y, entries, zexits, pending, log, anon):
        # pending: None, or (club_name, vertex) : vertex that the last event sent into that club
        # entries: list of (club, vertex)
        clubs = {'X': X, 'Y': Y}
        # choose next listed event: which club is activated
        for cname in ('X', 'Y'):
            if pending is not None and pending[0] != cname:
                continue
            C = clubs[cname]
            if C.act >= 3:
                continue                      # 4th activation = earlier bad event
            # D4: a club that sent e1 and e2 is never active again
            if C.sent_entries == 2 and len(entries) == 2:
                continue
            if len(entries) == 0 and cname == 'Y' and False:
                pass
            arr_opts = [pending[1]] if pending is not None else ['x%d' % anon]
            for v in arr_opts:
                C2 = C.copy()
                C2.act += 1
                C2.members = C2.members + [(v, True)]
                k4 = list(C2.members)
                unmoved = [m for m, mv in k4 if not mv]
                # originals are interchangeable: send the first unmoved one (labels only)
                u = unmoved[0]
                C2.members = [(m, mv) for m, mv in k4 if m != u]
                nX, nY = (C2, Y) if cname == 'X' else (X, C2)
                nanon = anon + (0 if pending is not None else 1)
                ev = dict(club=cname, arrival=v, k4=[m for m, _ in k4], moved=[m for m, mv in k4 if mv], sent=u)
                # (1) entry into Z
                first_ok = (len(entries) > 0) or cname == 'X'
                if first_ok:
                    C3 = C2.copy()
                    C3.sent_entries += 1
                    n2X, n2Y = (C3, Y) if cname == 'X' else (X, C3)
                    ne = entries + [(cname, u)]
                    if len(ne) == 3:
                        if not (ne[0][0] == ne[1][0] == ne[2][0]):
                            out.append(log + [dict(ev, dest='Z', exit=None)])
                    else:
                        zx = 'a' if len(ne) == 1 else 'b'
                        for dest in ('X', 'Y', 'away0', 'away1'):
                            ev2 = dict(ev, dest='Z', exit=(zx, dest))
                            if dest in ('X', 'Y'):
                                rec(n2X, n2Y, ne, zexits + [(zx, clubs[dest].part, dest)], (dest, zx), log + [ev2], nanon)
                            else:
                                rec(n2X, n2Y, ne, zexits + [(zx, int(dest[-1]), None)], None, log + [ev2], nanon)
                # (2) to the other listed club
                other = 'Y' if cname == 'X' else 'X'
                rec(nX, nY, entries, zexits, (other, u), log + [dict(ev, dest=other)], nanon)
                # (3) away
                rec(nX, nY, entries, zexits, None, log + [dict(ev, dest='away')], nanon)

    rec(Club('X', 0), Club('Y', 1), [], [], None, [], 0)
    return out


def signature(h, sym_g=False):
    ents = [(e['club'], e['sent']) for e in h if e['dest'] == 'Z']
    cl = [c for c, _ in ents]
    R = 'X' if cl.count('X') == 2 else 'Y'
    S = 'Y' if R == 'X' else 'X'
    pattern = {(True, True, False): 'I', (True, False, True): 'II', (False, True, True): 'III'}[tuple(c == R for c in cl)]
    idx_m = [i for i, e in enumerate(h) if e['dest'] == 'Z' and e['club'] == R]
    idx_s = [i for i, e in enumerate(h) if e['dest'] == 'Z' and e['club'] == S][0]
    m1, m2 = idx_m
    Ract = [i for i, e in enumerate(h) if e['club'] == R]
    j = len([i for i in Ract if m1 < i <= m2])
    e_, e2_ = h[m1]['sent'], h[m2]['sent']
    g1 = h[m1]['arrival']
    g2 = [v for v in h[m1]['k4'] if v not in (e_, e2_, g1)][0]
    ws = [h[i]['arrival'] for i in Ract if m1 < i <= m2]
    Sset = set(h[idx_s]['k4']) - {h[idx_s]['sent']}
    exits = {}
    for e in h:
        if e['dest'] == 'Z' and e['exit']:
            zx, dest = e['exit']
            part = {'X': 0, 'Y': 1, 'away0': 0, 'away1': 1}[dest]
            exits[zx] = part
    co = set()
    roles = {'g1': g1, 'g2': g2}
    for i, w in enumerate(ws):
        roles['w%d' % (i + 1)] = w
    for r, v in roles.items():
        if v in ('a', 'b'):
            co.add((r, v))
        elif v in Sset:
            co.add((r, 'S'))
    for z in ('a', 'b'):
        if z in Sset:
            co.add((z, 'S'))
    if sym_g and j == 1:
        # g1, g2 not distinguished: canonical form under the swap
        def sw(c):
            return frozenset((({'g1': 'g2', 'g2': 'g1'}.get(r, r)), v) for r, v in c)
        c1, c2 = frozenset(co), sw(co)
        co = min(c1, c2, key=lambda s: sorted(s))
    return (pattern, j, exits['a'], exits['b'], tuple(sorted(co)))


def extra_info(h):
    """secondary information kept per case (sub-variants the model must allow)."""
    ents = [i for i, e in enumerate(h) if e['dest'] == 'Z']
    info = {}
    info['KA_is_next_send'] = (ents[1] == ents[0] + 1 and h[ents[1]]['arrival'] == 'a')
    info['KB_is_next_send'] = (ents[2] == ents[1] + 1 and h[ents[2]]['arrival'] == 'b')
    return info


def main():
    H = histories()
    for sym in (False, True):
        cases = collections.defaultdict(list)
        for h in H:
            cases[signature(h, sym)].append(h)
        cnt = collections.Counter(k[0] for k in cases)
        cntj = collections.Counter((k[0], k[1]) for k in cases)
        tag = 'g1,g2 symmetric when j=1' if sym else 'g1 := arrival at m1 (labelled)'
        print('convention:', tag)
        print('  histories:', len(H), ' cases:', len(cases))
        for p in ('I', 'II', 'III'):
            print('  pattern %-3s %3d   (j=1: %d, j=2: %d)' % (p, cnt[p], cntj[(p, 1)], cntj[(p, 2)]))
        if not sym:
            lst = sorted(cases)
            json.dump([dict(id='%s-%d' % (k[0], n), pattern=k[0], j=k[1], a_to=k[2], b_to=k[3], co=[list(c) for c in k[4]],
                            n_histories=len(cases[k]))
                       for n, k in enumerate(lst)], open('cases_labelled.json', 'w'), indent=0)
        else:
            lst = sorted(cases)
            json.dump([dict(pattern=k[0], j=k[1], a_to=k[2], b_to=k[3], co=[list(c) for c in k[4]]) for k in lst],
                      open('cases_symmetric.json', 'w'), indent=0)
    return H


if __name__ == '__main__':
    main()
