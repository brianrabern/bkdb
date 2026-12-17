"""Soundness self-test of xch.violations: on true size-maximum partitions of small random graphs it must find nothing;
on admissible partitions one below the maximum it should often find something."""
import sys, random, itertools
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import xch
def col3(vs, adj):
    vs=list(vs); col={}
    def rec(i):
        if i==len(vs): return True
        v=vs[i]
        for c in range(3):
            if all(col.get(u)!=c for u in adj[v]):
                col[v]=c
                if rec(i+1): return True
                del col[v]
        return False
    return rec(0)
def run(n, p, seed):
    rnd=random.Random(seed); adj={i:set() for i in range(n)}
    for i in range(n):
        for j in range(i+1,n):
            if rnd.random()<p: adj[i].add(j); adj[j].add(i)
    best=-1; parts=[]
    for v in range(n):
        others=[u for u in range(n) if u!=v]
        for asg in itertools.product((0,1,2), repeat=n-1):
            S=[[],[],[]]
            for u,a in zip(others,asg): S[a].append(u)
            if len(S[2])<best-1: continue
            if not xch.bipartite(set(S[2]),adj): continue
            if not col3(S[0],adj) or not col3(S[1],adj): continue
            parts.append((len(S[2]),v,asg))
            best=max(best,len(S[2]))
    res={'max':[0,0],'sub':[0,0]}
    for size,v,asg in parts:
        if size not in (best,best-1): continue
        others=[u for u in range(n) if u!=v]; part={u:a for u,a in zip(others,asg)}
        nb=[u for u in adj[v] if part[u]==2]
        if len(nb)!=2: continue
        # component of v in S3+v must be an odd cycle
        S3=set(u for u in others if part[u]==2)
        comp=[v]; prev=v; cur=nb[0]; ok=True
        while cur!=v:
            comp.append(cur); nx=[u for u in adj[cur] if (u in S3 or u==v) and u!=prev]
            if len(nx)!=1: ok=False; break
            prev,cur=cur,nx[0]
            if len(comp)>n: ok=False; break
        if not ok or len(comp)%2==0 or len(comp)<3: continue
        if any(len([u for u in adj[c] if u in S3 or u==v])!=2 for c in comp): continue
        # relabel: cycle first, then 3-part vertices, then other S3
        order=comp+[u for u in others if part[u] in (0,1)]+[u for u in S3 if u not in comp]
        idx={u:i for i,u in enumerate(order)}; L=len(comp); M=n
        w=dict(L=L,M=M,SX=[idx[u] for u in S3 if u not in comp],used=[True]*M,
               part=[2 if (i<L or part.get(order[i])==2) else part[order[i]] for i in range(M)],
               edges=[(min(idx[a],idx[b]),max(idx[a],idx[b])) for a in range(n) for b in adj[a] if a<b],U=[[0,0,0] for _ in range(M)])
        vio=xch.violations(w,kmax=2,limit=1)
        k='max' if size==best else 'sub'
        res[k][0]+=1; res[k][1]+= (1 if vio else 0)
        if k=='max' and vio: print('FALSE VIOLATION', n,p,seed,v,asg,vio[0]); return res
    return res
tot={'max':[0,0],'sub':[0,0]}
for seed in range(int(sys.argv[1]) if len(sys.argv)>1 else 12):
    for n,p in ((8,0.75),(9,0.7),(9,0.85)):
        r=run(n,p,seed)
        for k in tot:
            tot[k][0]+=r[k][0]; tot[k][1]+=r[k][1]
    print(seed, tot, flush=True)
