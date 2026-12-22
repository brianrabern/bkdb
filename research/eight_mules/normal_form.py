
# For k and n: a graph on n vertices with all degrees k-1 or k, no k-clique, not (k-1)-colourable, containing a
# (k-1)-clique Q = {0..k-2} such that every vertex outside Q has at most one neighbour in Q ("normal form").
# The graph must be vertex-critical (every vertex-deleted subgraph is (k-1)-colourable).
# k = 9 is the situation of an 8-clique in a minimum counterexample (le_one_of_eight). Usage: K NLO NHI SECONDS OUT
import itertools, json, sys, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
def colourable(S,E,c):
    S=sorted(S); s=Cadical153(); y={(v,j):1+i*c+j for i,v in enumerate(S) for j in range(c)}
    for v in S: s.add_clause([y[v,j] for j in range(c)])
    for (a,b) in E:
        if a in y_keys(S) and b in y_keys(S):
            for j in range(c): s.add_clause([-y[a,j],-y[b,j]])
    r=s.solve(); s.delete(); return r
def y_keys(S): return set(S)
def search(k,n,TL):
    V=range(n); t0=time.time(); c=k-1; Q=list(range(c)); key=lambda a,b:(min(a,b),max(a,b))
    nv=[0]; e={}
    for a,b in itertools.combinations(V,2):
        if b>=c: nv[0]+=1; e[a,b]=nv[0]
    outer=Cadical153()
    for v in V:
        lits=[e[key(v,u)] for u in V if u!=v and key(v,u) in e]; base=(c-1) if v<c else 0
        enc=CardEnc.atmost(lits=lits,bound=k-base,top_id=nv[0],encoding=EncType.seqcounter); nv[0]=max(nv[0],enc.nv); [outer.add_clause(x) for x in enc.clauses]
        enc=CardEnc.atleast(lits=lits,bound=k-1-base,top_id=nv[0],encoding=EncType.seqcounter); nv[0]=max(nv[0],enc.nv); [outer.add_clause(x) for x in enc.clauses]
    for u in range(c,n):
        for a,b in itertools.combinations(Q,2): outer.add_clause([-e[a,u],-e[b,u]])
    # k-cliques: at most one vertex of Q can be in a clique with an outside vertex... cliques with >= 2 outside vertices
    for A in itertools.combinations(range(c,n),k-1):       # k-1 outside + at most 1 of Q
        base=[-e[p] for p in itertools.combinations(A,2)]
        for q in Q: outer.add_clause(base+[-e[q,u] for u in A])
    for A in itertools.combinations(range(c,n),k): outer.add_clause([-e[p] for p in itertools.combinations(A,2)])
    free=list(range(c,n))
    def lexge(u,v):
        prev=None
        for q in Q:
            a,b=e[q,u],e[q,v]; nv[0]+=1; eq=nv[0]
            if prev is None:
                outer.add_clause([a,-b]); outer.add_clause([-eq,a,-b]); outer.add_clause([-eq,-a,b]); outer.add_clause([eq,a,b]); outer.add_clause([eq,-a,-b])
            else:
                outer.add_clause([-prev,a,-b]); outer.add_clause([-eq,prev]); outer.add_clause([-eq,a,-b]); outer.add_clause([-eq,-a,b]); outer.add_clause([eq,-prev,a,b]); outer.add_clause([eq,-prev,-a,-b])
            prev=eq
    for u,v in zip(free,free[1:]): lexge(u,v)
    iv=[0]
    def inew(): iv[0]+=1; return iv[0]
    y={(v,j):inew() for v in V for j in range(c)}; sel={p:inew() for p in e}
    inner=Cadical153()
    for v in V:
        inner.add_clause([y[v,j] for j in range(c)])
        for j in range(c):
            for l in range(j+1,c): inner.add_clause([-y[v,j],-y[v,l]])
    for i in Q: inner.add_clause([y[i,i]])
    for (a,b),s in sel.items():
        for j in range(c): inner.add_clause([-s,-y[a,j],-y[b,j]])
    it=0; nc=0
    while True:
        if time.time()-t0>TL: return dict(k=k,n=n,status='UNDECIDED (time)',iterations=it,noncritical=nc,seconds=round(time.time()-t0,1))
        if not outer.solve(): return dict(k=k,n=n,status='NONE',iterations=it,noncritical=nc,seconds=round(time.time()-t0,1))
        m=outer.get_model(); on={p for p,x in e.items() if m[x-1]>0}
        if not inner.solve(assumptions=[sel[p] if p in on else -sel[p] for p in e]):
            E=on|set(itertools.combinations(Q,2)); S=set(V)        # shrink to a vertex-critical induced subgraph
            for v in list(V):
                if not colourable(S-{v},E,c): S.discard(v)
            if len(S)==n: return dict(k=k,n=n,status='FOUND',iterations=it,noncritical=nc,seconds=round(time.time()-t0,1),edges=sorted(E))
            outer.add_clause([-e[p] for p in on if p[0] in S and p[1] in S]); nc+=1   # no graph containing these edges is critical
            continue
        mm=inner.get_model(); phi={v:next(j for j in range(c) if mm[y[v,j]-1]>0) for v in V}
        outer.add_clause([x for (a,b),x in e.items() if phi[a]==phi[b]]); it+=1
if __name__=='__main__':
    k,lo,hi,TL,out=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4]),sys.argv[5]; res=[]
    for n in range(lo,hi+1):
        r=search(k,n,TL); res.append(r); print({a:b for a,b in r.items() if a!='edges'},flush=True); json.dump(res,open(out,'w'))
        if r['status']!='NONE': break
