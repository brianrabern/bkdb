"""Search by packing low cliques into an adversarial cover of high colorings.

Each high clique is padded to four positions. A position in a clique
of size s may occur at most 6-s times. Unused capacity is allowed.
No third contact in one piece, no repeated contact at a high four
from one low, and at least three distinct highs per piece in this search.
"""
from collections import Counter
from functools import lru_cache
from itertools import chain, combinations, combinations_with_replacement, permutations, product

import sys


class Board:
    def __init__(self, sizes):
        self.sizes = sizes
        self.ports = tuple(4*i+j for i,s in enumerate(sizes) for j in range(s))
        self.budget = tuple(6-s if k < s else 0 for s in sizes for k in range(4))
        self.colors = [(0,1,2,3)+sum(p, ()) for p in
                       product(*(permutations(range(4)) for _ in sizes[1:]))]
        self.full = (1 << len(self.colors))-1
        self.byrow = {}

    def rows(self, n):
        if n not in self.byrow:
            self.byrow[n] = [a for a in combinations(self.ports, n)
                             if all(self.sizes[i] != 4 or sum(x//4==i for x in a) <= 1
                                    for i in range(len(self.sizes)))]
        return self.byrow[n]

    @lru_cache(None)
    def masks(self, a):
        # Every row in a blocked complete piece sees the same set of colors
        # with no repetitions. Entries of this table index those sets.
        out = {}
        for k, c in enumerate(self.colors):
            m = sum(1 << j for j in set(c[x] for x in a))
            if bin(m).count('1') == len(a):
                out[m] = out.get(m, 0) | (1 << k)
        return out

    def blocked(self, piece):
        mask = 0
        for col, bits in self.masks(piece[0]).items():
            for row in piece[1:]:
                bits &= self.masks(row).get(col, 0)
            mask |= bits
        return mask

    def pieces(self):
        for s in range(1, 5):
            for p in combinations_with_replacement(self.rows(5-s), s):
                bill = Counter(chain.from_iterable(p))
                if len(bill)<3 or max(bill.values())>2:
                    continue
                b = self.blocked(p)
                if b and b != self.full:
                    yield p, b

    def search(self, limit):
        # Try a large first attacker, then always attack a currently
        # surviving assignment. A full cover is detectable in this order.
        masks = list(self.pieces())
        size = lambda m: bin(m).count('1')
        masks.sort(key=lambda a: -size(a[1]))
        print('board', self.sizes, 'gadgets',len(masks), 'assignments',len(self.colors), flush=True)
        # Only positions of the same high clique may be renamed.
        def canonical(p):
            return min(tuple(sorted(tuple(sorted(sigma.get(x,x) for x in a)) for a in p))
                       for sigma in renamings(p,self.sizes))
        bill = [Counter(chain.from_iterable(p)) for p,_ in masks]
        bill = [tuple(c.items()) for c in bill]
        def indices(bits):
            while bits:
                bit = bits & -bits
                yield bit.bit_length()-1
                bits ^= bit

        # Index the dual incidence matrix. The k-th bit in row i is
        # present if candidate k forbids assignment i.
        dual = [0]*len(self.colors)
        forbid = [[0,0,0] for _ in self.budget]
        for i, (_,b) in enumerate(masks):
            bit = 1 << i
            for j in indices(b):
                dual[j] |= bit
            for j,n in bill[i]:
                for r in range(n):
                    forbid[j][r] |= bit

        def spend(i, cap, pool):
            nxt = list(cap)
            for j,n in bill[i]:
                nxt[j] -= n
                assert nxt[j]>=0
                if nxt[j]<2:
                    pool &= ~forbid[j][nxt[j]]
            return nxt, pool

        volumes = [size(b) for _,b in masks]
        def visit(rest, cap, chosen, pool, private):
            nonlocal nodes, best
            nodes += 1
            if limit and nodes>limit:
                raise TimeoutError
            if not rest:
                return [masks[t][0] for t in chosen]
            count = size(rest)
            best = min(best, count)
            slots = sum(cap)//4
            # Even disjoint masks no larger than the first available
            # cannot cover all survivors if their volumes fall short.
            if not pool or slots*volumes[(pool & -pool).bit_length()-1] < count:
                return
            # Some remaining piece must block the first survivor.
            live = dual[(rest & -rest).bit_length()-1] & pool
            for i in indices(live):
                pool ^= 1<<i
                b = masks[i][1]
                if any(not (x & ~b) for x in private):
                    continue
                nextcap, available = spend(i, cap, pool)
                answer = visit(rest & ~b, nextcap, chosen+[i], available,
                               [x & ~b for x in private]+[rest & b])
                if answer:
                    return answer
        best = len(self.colors)
        nodes = roots = 0
        pool = (1<<len(masks))-1
        # Enumerate one first piece of maximum covered volume, up to symmetry.
        for i,(p,b) in enumerate(masks):
            if size(b)*(sum(self.budget)//4) < len(self.colors):
                break
            if canonical(p) != p:
                continue
            roots += 1
            # Restrict to maximum volume at this first step. Other
            # pieces with that same volume can precede i in sorted order.
            while volumes[(pool & -pool).bit_length()-1] > volumes[i]:
                pool ^= pool & -pool
            cap, available = spend(i, self.budget, pool ^ (1<<i))
            try:
                hit = visit(self.full & ~b, cap, [i], available, [b])
            except TimeoutError:
                print('incomplete',nodes,roots,best, flush=True)
                return
            if hit:
                print('cover',hit, flush=True)
                return hit
        print('complete: no cover',nodes,'nodes',roots,'roots',flush=True)


def renamings(p, sizes):
    used = sorted(set(chain.from_iterable(p)))
    ranges = [[x for x in used if x//4==i] for i in range(len(sizes))]
    choices = [permutations(range(4*i,4*i+s),len(ranges[i])) for i,s in enumerate(sizes)]
    for images in product(*choices):
        yield dict(zip(used,chain.from_iterable(images)))


if __name__ == '__main__':
    for spec in sys.argv[1:]:
        Board(tuple(map(int,spec))).search(0)
