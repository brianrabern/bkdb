import sys, time, itertools, networkx as nx
from at import at_d1
n=int(sys.argv[1]); tag=sys.argv[2] if len(sys.argv)>2 else ''; out=open(f'at_min_{n}{tag}.g6','w'); outall=open(f'at_all_{n}{tag}.g6','w')
t0=time.time(); tot=at=mn=0
for line in sys.stdin:
    s=line.strip()
    if not s: continue
    tot+=1; G=nx.from_graph6_bytes(s.encode())
    if not at_d1(G): continue
    at+=1; outall.write(s+'\n')
    minimal=True
    for r in range(6,n):
        for S in itertools.combinations(range(n),r):
            H=G.subgraph(S)
            if min(d for _,d in H.degree())<3: continue
            if at_d1(H): minimal=False; break
        if not minimal: break
    if minimal: mn+=1; out.write(s+'\n')
    if tot%5000==0: print(n,tot,at,mn,f'{time.time()-t0:.0f}s',flush=True)
print('n=%d: graphs %d, d1-AT %d, minimal %d (%.0fs)'%(n,tot,at,mn,time.time()-t0),flush=True)
