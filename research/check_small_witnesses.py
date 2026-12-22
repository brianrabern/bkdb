"""Reproduce the integer table of SMALL_WITNESSES.md by two methods."""
from itertools import combinations, combinations_with_replacement, product
from math import comb

def by_lists():
    for p in combinations_with_replacement(range(6),9):
        yield sum(p), tuple(sum(x+y>=t for x,y in combinations(p,2)) for t in (6,7))

def by_counts():
    for c in product(range(10),range(8),range(5),range(4),range(3)):
        if sum(c)>9: continue
        m=sum(i*x for i,x in enumerate(c,1))
        if m>14: continue
        yield m, tuple(sum(x*y for (i,x),(j,y) in combinations(enumerate(c,1),2) if i+j>=t)
                       +sum(comb(x,2) for i,x in enumerate(c,1) if 2*i>=t) for t in (6,7))

rows=[]
for method in (by_lists,by_counts):
    out=[(m,v) for m,v in method() if 7<=m<=14]
    rows.append(sorted(out))
assert rows[0]==rows[1]
print(len(rows[0]), 'weight profiles verified')
for i in range(2):
    table=[max(v[i] for m,v in rows[0] if m==s) for s in range(7,15)]
    print('threshold',i+6,table)
    assert table==[list(range(2,10)),[1,1,2,2,3,3,4,5]][i]
