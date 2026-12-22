"""Check the integer consequences in docs/SEVERAL_BLOCKS.md, not graph existence."""
from itertools import product

# Before parity the density bound gives n <= floor(138/5) = 27.
cases = [(n,h,b) for n,h,b in product(range(8,28),range(2,15),range(13))
         if h+b <= min(n,14) and h < n and (n-h)%2 == 0 and 5*n <= 7*h+40]
assert max(n for n,h,b in cases) == 26
assert max(n for n,h,b in cases if b >= 3) == 23
for b in range(3):
    assert not any(7 <= b+a-1 and 7 <= b+9-a for a in range(1,10))
small = [(n,h,b,(2*n-h-b)//9) for n,h,b in cases if b <= 2]
assert max(2*n-h-b for n,h,b,k in small) == 38
assert max(k for n,h,b,k in small) == 4
assert max(n+k for n,h,b,k in small) == 30
assert max(2*n-h-36 for n,h,b,k in small if k == 4) == 2
print('b   max n   max initial independent vertices used in exchanges')
for boundary in sorted({b for n,h,b in cases}):
    order = max(n for n,h,b in cases if b == boundary)
    count = max((k for n,h,b,k in small if b == boundary),default='-')
    print(f'{boundary}   {order:5}   {count}')

assert max(n for n,h,b in cases if h <= 9) == 19
assert [p for p in range(16,31) if 5*(p-10) <= 2*p] == [16]
assert [s for s in range(5,8) if 21%s == 0] == [7]

# THREE_PARTICIPANTS.md. Count the cut after adding t independent
# vertices with all nine neighbours in the witness.
assert max(2*n-h-27 for n,h,b,k in small) == 11
assert max(2*n-h-18 for n,h,b,k in small if h <= 9) == 11
assert all(n+3 <= 29 for n,h,b,k in small)
assert max(h for n,h,b in cases if b >= 3) == 11
# Enumerate positive multiplicities of eight cut colours, total <=11.
assert min(j*(9-j) for j in range(2,8)) == 14
def multiplicities(total, parts):
    if parts == 1:
        yield (total,)
    else:
        for first in range(1, total-parts+2):
            for rest in multiplicities(total-first, parts-1):
                yield (first,)+rest
profiles = [m for d in range(8,12) for m in multiplicities(d,8)]
assert min(m.count(1) for m in profiles) == 5
assert max(max(m) for m in profiles) < 8
print(f'Cut bounds passed for {len(small)} numerical witness cases and {len(profiles)} colour profiles.')

# EXCHANGE_BOUNDARY.md. Both sets can be chosen nonempty.
assert [(b,a) for b in range(6) for a in range(1,10)
        if max(1,8-a)*max(1,a-2) <= b] == [(5,3),(5,7)]
remaining = [(n,h,b) for n,h,b in cases if b >= 6]
assert max(n for n,h,b in remaining) == 18
assert max(h for n,h,b in remaining) == 8
print('After the five-edge argument, maximum n by b:',
      {b:max(n for n,h,c in remaining if c==b) for b in sorted({c for n,h,c in remaining})})

# LARGE_BOUNDARY.md. Count complement edges and odd-cycle bounds.
rows = []
for n,h,b in sorted(remaining):
    if n<17:
        continue
    m=h+b
    t=n-m
    lower=(m*(m-1)-7*m-h+t*(8-t)+1)//2
    upper=max(q+2*(m-q)+(m-q)**2//4 for q in range(5,m+1,2))
    rows.append((n,h,b,lower,upper))
assert rows == [(17,7,6,37,37),(17,7,7,46,43),(18,8,6,46,43)]
print('Large-boundary rows (n,h,b,lower,odd-cycle upper):',rows)
