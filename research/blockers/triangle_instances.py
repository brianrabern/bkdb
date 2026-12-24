"""Emit canonical incidence multisets for triangle_extensions.cpp."""
from private_triples import instances
import sys

shapes = {
    6: [(6,)*4 + (3,3), (6,)*4 + (5,4), (6,)*5 + (3,), (6,)*6],
    7: [(6,6,5,4,3,3,3), (6,5,5,5,3,3,3), (6,6,6,6,3,3,3)],
    8: [(6,6,6,6,3,3,3,3)],
}

if __name__ == '__main__':
    t = int(sys.argv[1])
    for ds in shapes[t]:
        n = 0
        for rr, _ in instances(t, sum(ds)//3, ds):
            print(' '.join(''.join(map(str, row)) for row in rr))
            n += 1
        print(ds, n, file=sys.stderr, flush=True)
