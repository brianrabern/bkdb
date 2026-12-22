
# Forcing-gadget ladder. For K and n: is there a vertex-critical graph on n vertices, not (K-1)-colourable, all
# degrees K-1 or K, no K-clique, containing a (K-1)-clique Q whose outside vertices each see at most one vertex
# of Q?  Contacts are fixed: t vertices of Q have two outside neighbours, the others one (t = 0..K-1), all
# distinct. Unknown: the edges among the n-(K-1) outside vertices. "Gadget size" = n-(K-1).
# With CLOSURE=1 in the environment the graph must also satisfy the edge-addition condition that a smallest
# counterexample satisfies: for every matching M of non-adjacent contact vertices (at most MAXM edges), G - Q + M is
# (K-1)-colourable unless M creates a K-clique.
# With GLOBAL=1 every (K-1)-clique of the outside part must be in normal form as well.
# Usage: [CLOSURE=1 MAXM=m GLOBAL=1] ladder.py K N SECONDS_PER_T OUT [T_ONLY]
import itertools, json, sys, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
def colourable(S,E,c):
    S=sorted(S); idx={v:i for i,v in enumerate(S)}; s=Cadical153()
    for v in S: s.add_clause([1+idx[v]*c+j for j in range(c)])
    for (a,b) in E:
        if a in idx and b in idx:
            for j in range(c): s.add_clause([-(1+idx[a]*c+j),-(1+idx[b]*c+j)])
    r=s.solve(); s.delete(); return r
CLOSURE=0; MAXM=99; GLOBAL=0
def search(K,n,t,TL):
    c=K-1; m=c+t; t0=time.time()
    if c+m>n: return None
    V=range(n); Q=list(range(c)); O=list(range(c,n)); con=list(range(c,c+m)); rest=list(range(c+m,n))
    fixed=set(itertools.combinations(Q,2))|{(i,c+i) for i in range(c)}|{(i,2*c+i) for i in range(t)}
    nv=[0]; e={}
    for p in itertools.combinations(O,2): nv[0]+=1; e[p]=nv[0]
    key=lambda a,b:(min(a,b),max(a,b))
    outer=Cadical153()
    for v in O:
        lits=[e[key(v,u)] for u in O if u!=v]; base=1 if v in con else 0
        enc=CardEnc.atmost(lits=lits,bound=K-base,top_id=nv[0],encoding=EncType.seqcounter); nv[0]=max(nv[0],enc.nv); [outer.add_clause(x) for x in enc.clauses]
        enc=CardEnc.atleast(lits=lits,bound=K-1-base,top_id=nv[0],encoding=EncType.seqcounter); nv[0]=max(nv[0],enc.nv); [outer.add_clause(x) for x in enc.clauses]
    for A in itertools.combinations(O,K): outer.add_clause([-e[p] for p in itertools.combinations(A,2)])
    if GLOBAL:
        for A in itertools.combinations(O,K-1):
            base=[-e[p] for p in itertools.combinations(A,2)]
            for u in O:
                if u in A: continue
                for x_,y_ in itertools.combinations(A,2): outer.add_clause(base+[-e[key(u,x_)],-e[key(u,y_)]])
            # a vertex of Q cannot see two vertices of an outside clique: its two contacts are the only candidates
        for i in range(t):
            pass
    def lexge(u,v,cols):
        prev=None
        for q in cols:
            a,b=e[key(q,u)],e[key(q,v)]; nv[0]+=1; eq=nv[0]
            if prev is None:
                outer.add_clause([a,-b]); outer.add_clause([-eq,a,-b]); outer.add_clause([-eq,-a,b]); outer.add_clause([eq,a,b]); outer.add_clause([eq,-a,-b])
            else:
                outer.add_clause([-prev,a,-b]); outer.add_clause([-eq,prev]); outer.add_clause([-eq,a,-b]); outer.add_clause([-eq,-a,b]); outer.add_clause([eq,-prev,a,b]); outer.add_clause([eq,-prev,-a,-b])
            prev=eq
    for u,v in zip(rest,rest[1:]): lexge(u,v,con)          # the non-contact vertices are interchangeable
    for i in range(t): lexge(c+i,2*c+i,[w for w in O if w not in (c+i,2*c+i)])   # so are the two contacts of q_i
    iv=[0]
    def inew(): iv[0]+=1; return iv[0]
    y={(v,j):inew() for v in V for j in range(c)}; sel={p:inew() for p in e}
    inner=Cadical153()
    for v in V:
        inner.add_clause([y[v,j] for j in range(c)])
        for j in range(c):
            for l in range(j+1,c): inner.add_clause([-y[v,j],-y[v,l]])
    for i in Q: inner.add_clause([y[i,i]])
    for (a,b) in fixed:
        for j in range(c): inner.add_clause([-y[a,j],-y[b,j]])
    for (a,b),s in sel.items():
        for j in range(c): inner.add_clause([-s,-y[a,j],-y[b,j]])
    # prefer colourings whose classes among the outside vertices are as equal as possible: they give shorter clauses
    act=inew(); cap=-(-len(O)//c); top=[iv[0]]
    for j in range(c):
        enc=CardEnc.atmost(lits=[y[v,j] for v in O],bound=cap,top_id=top[0],encoding=EncType.seqcounter); top[0]=max(top[0],enc.nv)
        for cl in enc.clauses: inner.add_clause(cl+[-act])
    it=0; nc=0; ncl=0; hist={}
    def out(st,**kw): return dict(K=K,n=n,t=t,gadget=n-c,status=st,colourings=it,noncritical=nc,closure_fail=ncl,failing_matching_sizes=hist,seconds=round(time.time()-t0,1),**kw)
    while True:
        if time.time()-t0>TL: return out('UNDECIDED (time)')
        if not outer.solve(): return out('NONE')
        mdl=outer.get_model(); on={p for p,x in e.items() if mdl[x-1]>0}
        asm=[sel[p] if p in on else -sel[p] for p in e]
        if not inner.solve(assumptions=asm+[act]) and not inner.solve(assumptions=asm+[-act]):
            E=on|fixed; S=set(V)
            for v in list(V):
                if not colourable(S-{v},E,c): S.discard(v)
            if len(S)<n:
                outer.add_clause([-e[p] for p in on if p[0] in S and p[1] in S]); nc+=1; continue
            if not CLOSURE: return out('FOUND',edges=sorted(E))
            # edge-addition condition: for every matching M of non-adjacent contacts, (G - Q) + M is (K-1)-colourable
            # (matchings that create a K-clique are skipped). A failing M gives a clause as for non-critical graphs.
            adjO={v:{u for u in O if key(u,v) in on} for v in O}
            def hasKK(M):
                for (a,b) in M:
                    com=[u for u in adjO[a]&adjO[b]]
                    extra={x:set() for x in O}
                    for (p,q) in M: extra[p].add(q); extra[q].add(p)
                    for A in itertools.combinations(com,K-2):
                        if all((y_ in adjO[x_]) or (y_ in extra[x_]) for x_,y_ in itertools.combinations(A,2)): return True
                return False
            pairs=[p for p in itertools.combinations(con,2) if p not in on]
            bad=None
            def mats(k,i,M,used):
                if len(M)==k: yield list(M); return
                for j in range(i,len(pairs)):
                    a_,b_=pairs[j]
                    if a_ in used or b_ in used: continue
                    yield from mats(k,j+1,M+[(a_,b_)],used|{a_,b_})
            for k in range(1,min(MAXM,len(con)//2)+1):
                for M in mats(k,0,[],set()):
                    if not hasKK(M) and not colourable(set(O),on|set(M),c): bad=M; break
                if bad is not None: break
            if bad is not None: hist[len(bad)]=hist.get(len(bad),0)+1
            if bad is None: return out('FOUND',edges=sorted(E))
            S=set(O); EE=on|set(bad)
            for v in list(O):
                if not colourable(S-{v},EE,c): S.discard(v)
            outer.add_clause([-e[p] for p in on if p[0] in S and p[1] in S]); ncl+=1; continue
        mm=inner.get_model(); phi={v:next(j for j in range(c) if mm[y[v,j]-1]>0) for v in O}
        outer.add_clause([x for (a,b),x in e.items() if phi[a]==phi[b]]); it+=1
if __name__=='__main__':
    K,n,TL,outf=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]),sys.argv[4]; res=[]
    import os
    CLOSURE=int(os.environ.get('CLOSURE','0')); MAXM=int(os.environ.get('MAXM','99')); GLOBAL=int(os.environ.get('GLOBAL','0'))
    ts=[int(sys.argv[5])] if len(sys.argv)>5 else range(K)
    for t in ts:
        r=search(K,n,t,TL)
        if r is None: continue
        res.append(r); print({a:b for a,b in r.items() if a!='edges'},flush=True); json.dump(res,open(outf,'w'))
