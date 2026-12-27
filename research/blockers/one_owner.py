"""Root-only part of TRIANGLE_OWNERS.md. Python 3.10+, standard library.

Generate the input to the Lean replay with --lean. The proof uses all
placements of spare contacts, without bounding the number of triangles.
"""
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from sys import argv

COLORS = range(3)
IDENTITY = (0, 1, 2)
PERMS = list(permutations(COLORS))
FLIP = [next(p for p in PERMS[1:] if p[i] == i) for i in COLORS]


def shapes():
    """Terminals A, B are groups 0 and 1. Sort the anonymous groups."""
    for n in range(2, 7):
        seen = set()
        for a, b, extra in product(range(1, n), range(n), combinations(range(n), 2)):
            if b == 1:
                continue
            edges = ((0, a), (1, b), extra)
            if set(sum(edges, ())) != set(range(n)):
                continue
            shape = tuple(tuple(k for k, edge in enumerate(edges) if i in edge)
                          for i in range(n))
            key = shape[:2] + tuple(sorted(shape[2:]))
            if key not in seen:
                seen.add(key)
                yield key


@cache
def options(rows, terminal, q):
    """Necessary tests at one marked vertex. The root guard's single
    port has its original edge p and possibly a sixth edge of color q.
    The bits of flags specify which of these meet this vertex.
    """
    result = []
    free = set(COLORS) - {b for c, b in rows}
    for p, sixth, u, v in product(range(2), range(2), COLORS, COLORS):
        doubles = (1,) * u + (2,) * v
        root = [0] * p + [q] * sixth + list(doubles)
        spent = [c for c, b in rows] + root + ([terminal] if terminal else [])
        if any(spent.count(k) > 2 for k in COLORS):
            continue
        spare = tuple(k for k in COLORS for _ in range(2 - spent.count(k)))
        d = u + v
        if terminal:
            if len(rows) == 1:
                if root:
                    continue  # leaf guard disjoint from the root guard
            elif d > 2:
                continue
            elif free - {terminal}:
                # All three remaining slots must cover one selector.
                if len(rows) > 2 or any(c != z for c, b in rows for z in free - {terminal}):
                    continue
                if root and (d != 2 or p + sixth != 1):
                    continue
        elif len(rows) == 1 and d:
            c, b = rows[0]
            if any(x != 3 - b - c for x in doubles):
                continue
            if d == 1 and ((p and c != 0) or (sixth and q != c)):
                continue
            if d == 2 and (c != 0 or not sixth or q != b):
                continue
        # For an allowed fixed color, Clear or a joint root turn works
        # unless three spare slots are active or the root itself blocks.
        for z in free:
            if terminal and z != terminal:
                continue
            if not any(x != z for x in doubles):
                continue
            if sum(k != z for k in spare) >= 3:
                continue
            if z == 0 and (d == 4 or (d >= 2 and sixth and q != 0)):
                continue
            break
        else:
            result.append((p + 2 * sixth, doubles, spare))
    return result


def profiles():
    for shape in shapes():
        for x, y, extra in product([0, 2], [0, 1], permutations(COLORS, 2)):
            marks = [(x, 2 - x), (y, 1 - y), extra]
            local = tuple(tuple(marks[j] for j in group) for group in shape)
            for q in COLORS:
                choices = [options(row, i + 1 if i < 2 else 0, q)
                           for i, row in enumerate(local)]
                for slots in product(*choices):
                    flags, loads, spare = zip(*slots)
                    if sum(k & 1 for k in flags) > 1 or sum(k >> 1 for k in flags) > 2:
                        continue
                    if sorted(sum(loads, ())) == [1, 1, 2, 2]:
                        yield shape, marks, q, flags, loads, spare


def leaf(shape, i):
    return i < 2 and len(shape[i]) == 1


def clear_cut(shape, marks, q, flags, loads, spare):
    """Conservative upper bounds on active crossing ports."""
    for z in COLORS:
        for inside in product(range(2), repeat=len(shape)):
            if any(b == z and len({inside[i] for i, g in enumerate(shape) if j in g}) > 1
                   for j, (c, b) in enumerate(marks)):
                continue
            if z == 0 and inside[0] == inside[1]:
                continue
            cost = sum(1 if leaf(shape, i) and z == marks[i][1]
                       else sum(c != z for c in spare[i])
                       for i, v in enumerate(inside) if v)
            if cost > 2:
                continue
            for root in ([0, 1] if z == 0 else [1 - inside[2 - z]]):
                other = next((v for k, v in zip(flags, inside) if k & 1), 0)
                single = ((z != 0 and root != other) or
                          (z != q and sum(v for k, v in zip(flags, inside) if k & 2) == 1))
                active = sum(c != z for i, group in enumerate(loads)
                             if inside[i] != root for c in group)
                if not single or active < 2:
                    return True
    return False


def boards(shape, marks, q, flags, loads, spare):
    """Freeze large nonterminal groups. -1 represents any frozen
    vertex in initial-color coordinates. The root is n, its guard
    n+1, and the auxiliary selector n+2.
    """
    n = len(shape)
    core = [i for i in range(n) if i < 2 or len(spare[i]) <= 2]
    vertex = [i if i in core else -1 for i in range(n)]
    base = []
    for j, (c, b) in enumerate(marks):
        ends = [i for i, group in enumerate(shape) if j in group]
        pair = tuple((vertex[i], c) for i in ends)
        if pair[0] == pair[1]:
            continue
        base.append(pair + ((-1, b),))
        for i in core:
            if i not in ends and not leaf(shape, i) and b in spare[i]:
                base.append(pair + ((i, b),))
    other = next((vertex[i] for i, k in enumerate(flags) if k & 1), -1)
    base.append(((n, 0), (other, 0), (n+1, 0)))
    ends = [vertex[i] for i, k in enumerate(flags) if k & 2] + [-1, -1]
    base.append(((ends[0], q), (ends[1], q), (n+1, 0)))
    loose = [(i, c) for i in core for c in spare[i]]

    def targets(c):
        return [vertex[i] for i, group in enumerate(loads) for x in group if x == c]

    # Name the two doubled ports by their 1 edges. Try both pairings.
    for twos in sorted(set(permutations(targets(2)))):
        rows = base + [((n, c), (w, c), (n+1, p))
                       for c, ends in [(1, targets(1)), (2, twos)]
                       for p, w in enumerate(ends, 1)]
        yield n, rows, loose


def port_vectors(shape, marks, loose):
    """Restricted growth strings, modulo renaming three auxiliary ports."""
    def go(prefix, used):
        if len(prefix) == len(loose):
            yield tuple(prefix)
            return
        i, c = loose[len(prefix)]
        for p in range(min(3, used + 1)):
            if leaf(shape, i):
                b = marks[i][1]
                if any(v == i and ((c != b and d != b) != (prefix[j] == p))
                       for j, (v, d) in enumerate(loose[:len(prefix)])):
                    continue
            yield from go(prefix + [p], max(used, p + 1))
    yield from go([], 0)


def turn(state, z, group):
    return tuple(tuple(FLIP[z][c] for c in perm) if i in group else perm
                 for i, perm in enumerate(state))


def good(state, rows, loose):
    # For each initial color, all its loose occurrences and an unchanged
    # copy must use at most two colors. This covers unknown monochrome rows
    # and loose contacts that in fact share an edge.
    return (all(len({state[i][c] for i, c in row}) < 3 for row in rows)
            and all(len({state[i][c] for i, k in loose if k == c} | {c}) < 3
                    for c in COLORS))


def repair(n, rows, loose, ports):
    """Breadth first search, with a fixed outside and six choices
    of initial permutation per selector. Return a trace of length <= 2.
    """
    tests = rows + [((i, c), (-1, c), (n+2, p))
                    for (i, c), p in zip(loose, ports)]
    start = (IDENTITY,) * (n+1)
    queue = [(start + pair + (IDENTITY,), pair, ()) for pair in product(PERMS, repeat=2)]
    seen = {s for s, _, _ in queue}
    for state, pair, path in queue:
        for z in COLORS:
            groups = [{i} for i in range(-1, n+3)]
            for row in tests:
                colors = [state[i][c] for i, c in row]
                if colors.count(z) != 1:
                    continue
                link = {i for (i, c), x in zip(row, colors) if x != z}
                for group in groups[:]:
                    if link & group:
                        groups.remove(group)
                        link |= group
                groups.append(link)
            for group in groups:
                if -1 in group:
                    continue
                after = turn(state, z, group)
                if after in seen or not good(after, tests, loose):
                    continue
                seen.add(after)
                steps = path + ((z, group),)
                if len({after[n][0], after[0][1], after[1][2]}) < 3:
                    return pair, steps
                if len(steps) < 2:
                    queue.append((after, pair, steps))
    raise ValueError((n, rows, loose, ports))


def covers(n, rows, loose, pair, steps, ports):
    """Replay from scratch, permitting a renaming of auxiliary ports."""
    for renaming in PERMS:
        tests = rows + [((i, c), (-1, c), (n+2, renaming[p]))
                        for (i, c), p in zip(loose, ports)]
        state = (IDENTITY,) * (n+1) + pair + (IDENTITY,)
        for z, group in steps:
            state = turn(state, z, group)
            if not good(state, tests, loose):
                break
        else:
            if len({state[n][0], state[0][1], state[1][2]}) < 3:
                return True
    return False


def verify():
    counts = Counter()
    certificates = []
    for profile in profiles():
        counts['profiles'] += 1
        if clear_cut(*profile):
            counts['clear'] += 1
            continue
        for n, rows, loose in boards(*profile):
            counts['boards'] += 1
            todo = list(port_vectors(*profile[:2], loose))
            if not todo:
                raise ValueError(profile)
            counts['vectors'] += len(todo)
            plans = []
            while todo:
                plan = repair(n, rows, loose, todo[-1])
                plans.append(plan)
                rest = [v for v in todo if not covers(n, rows, loose, *plan, v)]
                if len(rest) >= len(todo):
                    raise ValueError('replay failed')
                todo = rest
            counts['plans'] += len(plans)
            certificates.append((n, rows, loose, profile[:2], plans))
    return counts, certificates


def emit(boards):
    """Encode normalized inputs and moves only. Lean checks all port choices."""
    print("import TripleReplayOwner\nopen TripleReplayOwner\n")
    print("-- Generated by research/blockers/one_owner.py --lean")
    print("def ownerCases : List Instance := [")
    entries = []
    for n, rows, loose, (shape, marks), plans in boards:
        def cell(slot):
            i, c = slot
            return 3 * (n + 3 if i == -1 else i) + c

        def order(slot):
            i, c = slot
            if leaf(shape, i):
                return (0, i, c == marks[i][1])
            return (1, i, False)

        stars = sum(leaf(shape, i) for i in (0, 1))
        cells = [cell(s) for s in sorted(loose, key=order)]
        fixed = [tuple(map(cell, r)) for r in rows]
        encoded = []
        for (g, h), path in plans:
            turns = [(z, sum(1 << i for i in group)) for z, group in path]
            if len(turns) == 1:
                turns.append((0, 0))
            encoded.append((PERMS.index(g), PERMS.index(h), *turns))
        entries.append(f"  ⟨{n}, {fixed}, {stars}, {cells}, {encoded}⟩")
    print(",\n".join(entries) + "]\n")
    print("set_option maxHeartbeats 200000000 in")
    print("theorem replayOwners : ownerCases.all check = true := by decide +kernel")
    print("#print axioms replayOwners")


if __name__ == '__main__':
    counts, certs = verify()
    if argv[1:] == ['--lean']:
        emit(certs)
    else:
        print(counts)
