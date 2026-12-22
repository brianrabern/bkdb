
# Graphs on n vertices, all degrees 7 or 8, no 8-clique, not 7-colourable, with fixed parts:
#   Q = 0..6 a 7-clique;  T = three pairwise non-adjacent vertices:
#   mode out: T = {7,8,9} (disjoint from Q);   mode in: T = {0,7,8} (one vertex of T in Q).
# Optional 4th argument 'T4': a fourth vertex (9 resp. 10 in mode out) joins T (independent 4-set disjoint from Q).
import itertools, json, sys, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
n=int(sys.argv[1]); mode=sys.argv[2]; TL=float(sys.argv[3]); out=sys.argv[4]; V=range(n); t0=time.time(); fixed={}
key=lambda a,b:(min(a,b),max(a,b))
for a,b in itertools.combinations(range(7),2): fixed[a,b]=True
T={'out':[7,8,9],'in':[0,7,8],'out4':[7,8,9,10]}[mode]
for a,b in itertools.combinations(T,2): fixed[key(a,b)]=False
nv=[0]; e={}
for a,b in itertools.combinations(V,2):
    if (a,b) not in fixed: nv[0]+=1; e[a,b]=nv[0]
outer=Cadical153()
for v in V:
    lits=[e[key(v,u)] for u in V if u!=v and key(v,u) in e]; base=sum(1 for u in V if u!=v and fixed.get(key(v,u)))
    enc=CardEnc.atmost(lits=lits,bound=8-base,top_id=nv[0],encoding=EncType.seqcounter); nv[0]=max(nv[0],enc.nv); [outer.add_clause(c) for c in enc.clauses]
    if 7-base>0:
        enc=CardEnc.atleast(lits=lits,bound=7-base,top_id=nv[0],encoding=EncType.seqcounter); nv[0]=max(nv[0],enc.nv); [outer.add_clause(c) for c in enc.clauses]
for A in itertools.combinations(V,8):
    prs=[key(a,b) for a,b in itertools.combinations(A,2)]
    if any(fixed.get(p) is False for p in prs): continue
    outer.add_clause([-e[p] for p in prs if p in e])
# the free outside vertices are interchangeable: order them by their adjacency to Q, read as a binary number
free=[v for v in V if v>6 and v not in T]
def lexge(u,v):                                    # row(u) >= row(v) on columns Q
    prev=None
    for q in range(7):
        a,b=e[key(q,u)],e[key(q,v)]
        nv[0]+=1; eq=nv[0]                         # eq: rows agree on columns 0..q
        if prev is None:
            outer.add_clause([a,-b]); outer.add_clause([-eq,a,-b]); outer.add_clause([-eq,-a,b]); outer.add_clause([eq,a,b]); outer.add_clause([eq,-a,-b])
        else:
            outer.add_clause([-prev,a,-b]); outer.add_clause([-eq,prev]); outer.add_clause([-eq,a,-b]); outer.add_clause([-eq,-a,b]); outer.add_clause([eq,-prev,a,b]); outer.add_clause([eq,-prev,-a,-b])
        prev=eq
for u,v in zip(free,free[1:]): lexge(u,v)
iv=[0]
def inew(): iv[0]+=1; return iv[0]
y={(v,k):inew() for v in V for k in range(7)}; sel={p:inew() for p in e}
inner=Cadical153()
for v in V:
    inner.add_clause([y[v,k] for k in range(7)])
    for k in range(7):
        for l in range(k+1,7): inner.add_clause([-y[v,k],-y[v,l]])
for i in range(7): inner.add_clause([y[i,i]])
for (a,b),s in sel.items():
    for k in range(7): inner.add_clause([-s,-y[a,k],-y[b,k]])
it=0; found=[]; st='NONE'
while True:
    if time.time()-t0>TL: st='UNDECIDED (time)'; break
    if not outer.solve(): break
    m=outer.get_model(); on={p for p,x in e.items() if m[x-1]>0}
    if not inner.solve(assumptions=[sel[p] if p in on else -sel[p] for p in e]):
        found.append(sorted(on|{p for p,b in fixed.items() if b})); outer.add_clause([-e[p] for p in on]+[e[p] for p in e if p not in on])
        if len(found)>=50: st='FOUND (stopped at 50)'; break
        continue
    mm=inner.get_model(); phi={v:next(k for k in range(7) if mm[y[v,k]-1]>0) for v in V}
    outer.add_clause([x for (a,b),x in e.items() if phi[a]==phi[b]]); it+=1
    if it%2000==0: print(it, round(time.time()-t0), flush=True)
if found and st=='NONE': st='FOUND'
json.dump(dict(n=n,mode=mode,status=st,iterations=it,seconds=round(time.time()-t0,1),found=found),open(out,'w')); print(st,it,len(found))
