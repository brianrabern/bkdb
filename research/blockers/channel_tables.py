"""Emit the finite input in TripleChannels.lean, between the marker comments."""
from functools import lru_cache
from itertools import permutations
from triangle_channels import COLORS, candidates, fits, load, shapes, sites, triples, usable


def role(k, z, a, b):
    return 12*(k == 'T') + 4*z + 2*(b > min(set(COLORS)-{z})) + (a != b)


def code(site):
    s, r = site
    def pack(entries):
        return sum(64**role(*e) for e in entries if e[0] != 'D')
    return sum(c*16**i for i, c in enumerate(load(s))), pack(s), pack(r)


def footprint(paths):
    return sum(8**(3*v+c) for a, b, u, w in paths for v, c in [(u, a), (u, b), (w, b)])


def table(name, kind, rows):
    print(f'def {name} : List {kind} := [')
    print(',\n'.join('  '+str(s) for s in rows)+']\n')


def emit():
    rooms = []
    for p in shapes():
        pool = [footprint([c[:4]]) for c in candidates(p) if fits(p, (c[:4],))]
        rooms.append((18+footprint(p), pool))
    table('rooms', 'Room', rooms)
    profiles = [(p, c) for p in shapes() for c in triples(p)]
    for n in (1, 2):
        records = sorted({r for p in profiles for pi in permutations(COLORS) for r in sites(p, pi)})
        good = usable(records)
        kept = [p for p in profiles if all(t in good for t in sites(p))]
        pool = sorted(set(code(s) for s in records))

        # Pick the cheapest rejection for each discarded profile.
        @lru_cache(None)
        def work(s, r):
            if max(load(s)) > 2:
                return 1
            _, u, v = code((s, r))
            shift = 6 * (((u ^ v).bit_length()-1)//6)
            side = 1 if (u >> shift) % 64 < (v >> shift) % 64 else 2
            return 1+sum(work(s+a, r+b) for a, b in records if (code((a, b))[side] >> shift) % 64)

        dead = set()
        for profile in profiles:
            if profile not in kept:
                options = [s for s in sites(profile) if s not in good]
                dead.add(code(min(options, key=lambda s: work(*s))))
        table('profiles'+str(n), '(List Site)', [list(map(code, sites(p))) for p in profiles])
        table('pool'+str(n), 'Site', pool)
        table('dead'+str(n), 'Site', sorted(dead))
        profiles = kept
    if profiles:
        raise AssertionError(profiles)


if __name__ == '__main__':
    emit()
