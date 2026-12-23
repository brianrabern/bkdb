"""k2.py: exhaustion of a K2 club of P3, seen at its three entries (no assumption on the rest of P3).

Z = {a, b} is a K2 component of P3. e1 enters (triangle e1 a b), a leaves, e2 enters (triangle e2 e1 b), b leaves,
e3 enters: the triangle e3 e2 e1 is exhausted. Each entrant leaves an active K4 at which S3F fails, so it has exactly
3 neighbours in its own former part, at least 4 in the other 3-part and exactly 2 in P3.
The origin parts of e1, e2, e3 are, up to exchanging the 3-parts, 001 (pattern I), 010 (II) or 011 (III): two
entrants of the same origin part are adjacent, hence K4-mates, and 000 has one K4 sending three times (K6, see
../../../docs/archive/LEMMA9_AUDIT.md).

Moments P1, P2, P3: the partition at each entry (triangle active). They are not consecutive: anything may happen in
between, which the engine absorbs in the unnamed counts. Named vertices: a, b, e1, e2, e3 and, with MATES=1, the three
other vertices of each sending K4 where they are forced to be distinct from everything else (see code).

Run: python3 k2.py [M=14] [PAT=I,II,III] [DA=0,1] [DB=0,1] [KMAX=2] [TL=300]
"""
import sys, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from hist import Hist
ORIG = {'I': (0, 0, 1), 'II': (0, 1, 0), 'III': (0, 1, 1)}

def K2(M, pat, da, db):
    o1, o2, o3 = ORIG[pat]
    h = Hist(['a', 'b', 'e1', 'e2', 'e3'], M); ix = h.ix; m = h.m
    P1 = h.state('P1', part=dict(a=2, b=2, e2=o2, e3=o3), unc='e1', active=['e1', 'a', 'b'], kind='cyc', cyc=['e1', 'a', 'b'])
    P2 = h.state('P2', part=dict(a=da, b=2, e1=2, e3=o3), unc='e2', active=['e2', 'e1', 'b'], kind='cyc', cyc=['e2', 'e1', 'b'])
    P3 = h.state('P3', part=dict(a=da, b=db, e1=2, e2=2), unc='e3', active=['e3', 'e2', 'e1'], kind='cyc', cyc=['e3', 'e2', 'e1'])
    def view(st, v): return [w for w in h.views(st) if w['unc'] == ix[v]][0]
    for st, e, o in ((P1, 'e1', o1), (P2, 'e2', o2), (P3, 'e3', o3)):          # the entrant left a K4 at which S3F fails
        vw = view(st, e); m.Add(h.d(vw, ix[e], o) == 3); m.Add(h.d(vw, ix[e], 1 - o) >= 4)
    m.Add(h.d(view(P1, 'a'), ix['a'], da) == 3)                                # a leaves the first triangle for part da
    m.Add(h.d(view(P2, 'b'), ix['b'], db) == 3)                                # b leaves the second triangle for part db
    # vertices that are or will be in an active K4 sit in full clubs: K3 components while inactive
    for st, vs in ((P1, ['e2', 'e3']), (P2, ['a', 'e3']), (P3, ['a', 'b'])):
        for v in vs: m.Add(h.CL[ix[v], st['t']] == 1)
    return h

if __name__ == '__main__':
    a = dict(x.split('=') for x in sys.argv[1:]); M = int(a.get('M', 14)); res = {}
    for pat in a.get('PAT', 'I,II,III').split(','):
        for da in [int(x) for x in a.get('DA', '0,1').split(',')]:
            for db in [int(x) for x in a.get('DB', '0,1').split(',')]:
                h = K2(M, pat, da, db); print('==', pat, 'a->', da, 'b->', db, flush=True)
                res[pat, da, db] = h.run(kmax=int(a.get('KMAX', 2)), rounds=int(a.get('ROUNDS', 300)), tl=float(a.get('TL', 300)), quiet='V' not in a,
                                         out=a.get('OUT') and f"{a['OUT']}_{pat}_{da}{db}.json")
    for k, v in res.items(): print(k, v)
