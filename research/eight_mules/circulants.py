
import itertools, time, json, sys
from math import gcd
from functools import reduce
from pysat.solvers import Cadical153
def chi_gt7(n, adj):
    s=Cadical153(); y=lambda v,k: 1+v*7+k
    s.add_clause([y(0,0)])
    for v in range(n): s.add_clause([y(v,k) for k in range(7)])
    for u in range(n):
        for v in adj[u]:
            if u<v:
                for k in range(7): s.add_clause([-y(u,k),-y(v,k)])
    r=s.solve(); s.delete(); return not r
def has_k8(n, adj):
    # clique containing 0 (vertex-transitive)
    N0=sorted(adj[0])
    def ext(cl, cand, need):
        if need==0: return True
        for i,v in enumerate(cand):
            if len(cand)-i<need: return False
            if ext(cl+[v],[w for w in cand[i+1:] if w in adj[v]],need-1): return True
        return False
    return ext([0],N0,7)
out={}; t0=time.time(); lo,hi=int(sys.argv[1]),int(sys.argv[2])
for n in range(lo,hi+1):
    half=(n-1)//2; found=[]; cnt=0; seen=set()
    units=[u for u in range(1,n) if gcd(u,n)==1]
    for S in itertools.combinations(range(1,half+1),4):
        if reduce(gcd,S+(n,))!=1: continue
        key=min(tuple(sorted(min((u*s)%n,n-(u*s)%n) for s in S)) for u in units)
        if key in seen: continue
        seen.add(key); cnt+=1
        J=set(S)|{n-s for s in S}; adj=[{(v+j)%n for j in J} for v in range(n)]
        if chi_gt7(n,adj) and not has_k8(n,adj): found.append(S)
    out[n]=dict(circulants=cnt,found=found); print(n,cnt,found,round(time.time()-t0,1),flush=True)
    json.dump(out,open(sys.argv[3],'w'))
