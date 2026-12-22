"""Numerical checks in GAP_TWO.md. This is not a proof of graph statements."""
cases=[(n,h,b) for h in range(2,15) for b in range(15-h)
       for n in range(max(9,h+b), (7*h+26)//5+1) if (n-h)%2==0]
assert max(n for n,h,b in cases if h<=8)==16
assert max(b for n,h,b in cases if h>=9)==5
assert max(2*n-h-18 for n,h,b in cases if h==9)==7
assert max(2*n-h-27 for n,h,b in cases if h>=10)==7
assert [(b,a) for b in range(6) for a in range(1,10)
        if max(1,8-a)*max(1,a-2)<=b]==[(5,3),(5,7)]
for k in [2,3]:
    rows=[]
    for n,h,b in cases:
        if b or (k==2 and h!=9) or (k==3 and h<10): continue
        t=2*n-h-9*k
        d=n+k-t
        if t>=0 and n>=15 and (k==3 or n+2-10<=7):
            rows.append((h,n,d,t))
    print('k =',k,'(h,n,d,t):',rows)
    if k==2:
        assert rows==[(9,15,14,3)]
    else:
        assert rows==[(11,19,22,0),(12,20,22,1),(12,22,20,5),
                      (13,21,22,2),(13,23,20,6),(14,22,22,3),(14,24,20,7)]
        for h,n,d,t in rows:
            for a in range(d-16,7):
                if t>=3: assert a*(10-a-t)<8
print('Gap-two arithmetic passed.')
