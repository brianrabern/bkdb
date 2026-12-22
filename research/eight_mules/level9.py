
# A minimum counterexample at 9 containing an 8-clique Q, on n vertices: does one exist?  Structure imposed
# (each item is a Lean lemma or follows from criticality; docs/TOWARD_BK9.md section 38):
#  - Q = {0..7}; every outside vertex has at most one neighbour in any 8-clique (le_one_of_eight);
#  - t = 7 or 8 vertices of Q have two contacts, the others one (low_unique); contacts x_j = 8+j, y_j = 16+j;
#  - normal form (exists_nearly_regular): every vertex has degree 9 except at most 7 pairwise adjacent ones of degree 8;
#  - criticality at q_7: G - q_7 has an 8-colouring psi with psi(q_j) = j (j < 7); the missing colour 7 is then on
#    a contact of every vertex of Q, named x_j. So the x_j are pairwise non-adjacent. psi is part of the search.
#  - (S1) x_j cannot be recoloured in psi: y_j also has colour 7 or x_j sees colours 0..6; (S2) the class of colour 7
#    is maximal independent (move vertices into it); (S3) symmetry of q_0..q_6 broken by double lexicographic order.
#  - lazily, on each uncolourable candidate: le_one for all 8-cliques, vertex-criticality, and the edge-addition
#    condition for matchings of at most MAXM non-adjacent contacts (default 2).
# Usage: level9.py N T SECONDS OUT
import itertools, json, sys, time, os
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
def colourable(S,E,c=8):
    S=sorted(S); idx={v:i for i,v in enumerate(S)}; s=Cadical153()
    for v in S: s.add_clause([1+idx[v]*c+j for j in range(c)])
    for (a,b) in E:
        if a in idx and b in idx:
            for j in range(c): s.add_clause([-(1+idx[a]*c+j),-(1+idx[b]*c+j)])
    r=s.solve(); s.delete(); return r
def search(n,t,TL,MAXM):
    t0=time.time(); V=range(n); Q=list(range(8)); X=list(range(8,16)); Y=list(range(16,16+t)); W=list(range(16+t,n)); O=X+Y+W
    if n<16+t: return None
    con=set(X+Y); key=lambda a,b:(min(a,b),max(a,b))
    fixed=set(itertools.combinations(Q,2))|{(j,8+j) for j in range(8)}|{(j,16+j) for j in range(t)}
    nv=[0]
    def new(): nv[0]+=1; return nv[0]
    e={p:new() for p in itertools.combinations(O,2)}
    low={v:new() for v in O}
    psi={(v,k):new() for v in Y+W for k in range(8)}
    outer=Cadical153()
    for p in itertools.combinations(X,2): outer.add_clause([-e[p]])
    for v in Y+W:
        outer.add_clause([psi[v,k] for k in range(8)])
        for k in range(8):
            for l in range(k+1,8): outer.add_clause([-psi[v,k],-psi[v,l]])
        for x in X: outer.add_clause([-psi[v,7],-e[key(v,x)]])
    for j in range(min(t,7)): outer.add_clause([-psi[16+j,j]])
    for u,v in itertools.combinations(Y+W,2):
        for k in range(8): outer.add_clause([-e[u,v],-psi[u,k],-psi[v,k]])
    aux={}
    def both(u,v,k):                       # e[u,v] and psi[v,k]
        if (u,v,k) not in aux:
            z=new(); aux[u,v,k]=z; outer.add_clause([-z,e[key(u,v)]]); outer.add_clause([-z,psi[v,k]])
        return aux[u,v,k]
    for j in range(8):
        xj=8+j
        for k in range(7):
            if k==j: continue              # q_j itself has colour j (j < 7)
            cl=[both(xj,v,k) for v in Y+W]
            if j<t: cl.append(psi[16+j,7])
            outer.add_clause(cl)
    # (S2) the class of colour 7 is a maximal independent set: every other outside vertex has a neighbour in it
    for v in Y+W:
        outer.add_clause([psi[v,7]]+[e[key(v,x)] for x in X]+[both(v,u,7) for u in Y+W if u!=v])
    for v in O:
        lits=[e[key(v,u)] for u in O if u!=v]; full=8 if v in con else 9
        enc=CardEnc.atmost(lits=lits,bound=full,top_id=nv[0],encoding=EncType.seqcounter); nv[0]=max(nv[0],enc.nv); [outer.add_clause(x) for x in enc.clauses]
        enc=CardEnc.atleast(lits=lits+[low[v]],bound=full,top_id=nv[0],encoding=EncType.seqcounter); nv[0]=max(nv[0],enc.nv); [outer.add_clause(x) for x in enc.clauses]
    for u,v in itertools.combinations(O,2): outer.add_clause([-low[u],-low[v],e[u,v]])
    if t==7:
        for v in O:
            if v!=15: outer.add_clause([-low[v]])          # q_7 is low; another low vertex must be its neighbour x_7
    else:
        enc=CardEnc.atmost(lits=[low[v] for v in O],bound=7,top_id=nv[0],encoding=EncType.seqcounter); nv[0]=max(nv[0],enc.nv); [outer.add_clause(x) for x in enc.clauses]
    def lexge(u,v,cols):
        prev=None
        for q in cols:
            a,b=e[key(q,u)],e[key(q,v)]; eq=new()
            if prev is None:
                outer.add_clause([a,-b]); outer.add_clause([-eq,a,-b]); outer.add_clause([-eq,-a,b]); outer.add_clause([eq,a,b]); outer.add_clause([eq,-a,-b])
            else:
                outer.add_clause([-prev,a,-b]); outer.add_clause([-eq,prev]); outer.add_clause([-eq,a,-b]); outer.add_clause([-eq,-a,b]); outer.add_clause([eq,-prev,a,b]); outer.add_clause([eq,-prev,-a,-b])
            prev=eq
    for u,v in zip(W,W[1:]): lexge(u,v,X)
    if W:
        for j in range(6): lexge(8+j,9+j,W)
    iv=[0]
    def inew(): iv[0]+=1; return iv[0]
    y={(v,j):inew() for v in V for j in range(8)}; sel={p:inew() for p in e}
    inner=Cadical153()
    for v in V:
        inner.add_clause([y[v,j] for j in range(8)])
        for j in range(8):
            for l in range(j+1,8): inner.add_clause([-y[v,j],-y[v,l]])
    for i in Q: inner.add_clause([y[i,i]])
    for (a,b) in fixed:
        for j in range(8): inner.add_clause([-y[a,j],-y[b,j]])
    for (a,b),sv in sel.items():
        for j in range(8): inner.add_clause([-sv,-y[a,j],-y[b,j]])
    st=dict(colourings=0,le_one=0,noncritical=0,closure=0); found=[]
    def out(status): return dict(n=n,t=t,status=status,seconds=round(time.time()-t0,1),found=found,**st)
    while True:
        if time.time()-t0>TL: return out('UNDECIDED (time)')
        if not outer.solve(): return out('NONE' if not found else 'FOUND')
        mdl=outer.get_model(); on={p for p,x in e.items() if mdl[x-1]>0}
        if inner.solve(assumptions=[sel[p] if p in on else -sel[p] for p in e]):
            mm=inner.get_model(); phi={v:next(j for j in range(8) if mm[y[v,j]-1]>0) for v in O}
            outer.add_clause([x for (a,b),x in e.items() if phi[a]==phi[b]]); st['colourings']+=1; continue
        adj={v:set() for v in O}
        for a,b in on: adj[a].add(b); adj[b].add(a)
        def le_one_violation(ad):
            for v in O:
                for A7 in itertools.combinations(sorted(u for u in ad[v] if u>v),7):
                    if all(b in ad[a] for a,b in itertools.combinations(A7,2)):
                        A=(v,)+A7
                        for u in O:
                            if u in A: continue
                            nb=[a for a in A if a in ad[u]]
                            if len(nb)>=2: return A,u,nb[:2]
            return None
        r=le_one_violation(adj)
        if r:
            A,u,nb=r; outer.add_clause([-e[p] for p in itertools.combinations(sorted(A),2)]+[-e[key(u,nb[0])],-e[key(u,nb[1])]]); st['le_one']+=1; continue
        E=on|fixed; S=set(V)
        for v in list(V):
            if not colourable(S-{v},E): S.discard(v)
        if len(S)<n:
            outer.add_clause([-e[p] for p in on if p[0] in S and p[1] in S]); st['noncritical']+=1; continue
        pairs=[p for p in itertools.combinations(sorted(con),2) if p not in on]
        def mats(k,i,M,used):
            if len(M)==k: yield list(M); return
            for j in range(i,len(pairs)):
                a_,b_=pairs[j]
                if a_ in used or b_ in used: continue
                yield from mats(k,j+1,M+[(a_,b_)],used|{a_,b_})
        bad=None
        for k in range(1,MAXM+1):
            for M in mats(k,0,[],set()):
                ad2={v:set(adj[v]) for v in O}
                for a_,b_ in M: ad2[a_].add(b_); ad2[b_].add(a_)
                if k>1 and le_one_violation(ad2): continue      # the new edges must not create a 9-clique or break le_one
                if not colourable(set(O),on|set(M)): bad=M; break
            if bad is not None: break
        if bad is None:
            found.append(sorted(E)); outer.add_clause([-e[p] for p in on]+[e[p] for p in e if p not in on])
            if len(found)>=5: return out('FOUND (stopped at 5)')
            continue
        S=set(O); EE=on|set(bad)
        for v in list(O):
            if not colourable(S-{v},EE): S.discard(v)
        outer.add_clause([-e[p] for p in on if p[0] in S and p[1] in S]); st['closure']+=1
if __name__=='__main__':
    n,t,TL,outf=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]),sys.argv[4]
    r=search(n,t,TL,int(os.environ.get('MAXM','2')))
    json.dump(r,open(outf,'w')); print({a:b for a,b in (r or {}).items() if a!='found'}, 'found', len(r['found']) if r else None)
