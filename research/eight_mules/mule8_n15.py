
# Order 15, independence number >= 3. T = {0,1,2} pairwise non-adjacent, Q = {3..9} a 7-clique (argued: the graph
# minus T needs 7 colours on 12 vertices, so by Gallai's join theorem and degree <= 8 it holds K7 or C5 v K4, and
# C5 v K4 is impossible at order 15 by an edge count). Unknown: all other pairs. Wanted: all degrees 7 or 8,
# no 8-clique, not 7-colourable. One solver holds the graph, a second 7-colours each candidate.
import itertools, json, sys, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
n=15; V=range(n); T=[0,1,2]; Q=list(range(3,10)); S=list(range(10,15)); t0=time.time(); TL=float(sys.argv[1])
fixed={}
for a,b in itertools.combinations(T,2): fixed[a,b]=False
for a,b in itertools.combinations(Q,2): fixed[a,b]=True
nv=[0]; e={}
for a,b in itertools.combinations(V,2):
    if (a,b) not in fixed: nv[0]+=1; e[a,b]=nv[0]
key=lambda a,b:(min(a,b),max(a,b))
outer=Cadical153()
for v in V:
    lits=[e[key(v,u)] for u in V if u!=v and key(v,u) in e]; base=sum(1 for u in V if u!=v and fixed.get(key(v,u)))
    for enc in (CardEnc.atmost(lits=lits,bound=8-base,top_id=nv[0],encoding=EncType.seqcounter),):
        nv[0]=max(nv[0],enc.nv); [outer.add_clause(c) for c in enc.clauses]
    enc=CardEnc.atleast(lits=lits,bound=7-base,top_id=nv[0],encoding=EncType.seqcounter)
    nv[0]=max(nv[0],enc.nv); [outer.add_clause(c) for c in enc.clauses]
for A in itertools.combinations(V,8):
    prs=[key(a,b) for a,b in itertools.combinations(A,2)]
    if any(fixed.get(p) is False for p in prs): continue
    outer.add_clause([-e[p] for p in prs if p in e])
# inner 7-colouring, Q's colours fixed
iv=[0]
def inew(): iv[0]+=1; return iv[0]
y={(v,k):inew() for v in V for k in range(7)}; sel={p:inew() for p in e}
inner=Cadical153()
for v in V:
    inner.add_clause([y[v,k] for k in range(7)])
    for k in range(7):
        for l in range(k+1,7): inner.add_clause([-y[v,k],-y[v,l]])
for i,q in enumerate(Q): inner.add_clause([y[q,i]])
for (a,b),s in sel.items():
    for k in range(7): inner.add_clause([-s,-y[a,k],-y[b,k]])
it=0; found=[]; st='NONE'
while True:
    if time.time()-t0>TL: st='UNDECIDED (time)'; break
    if not outer.solve(): break
    m=outer.get_model(); on={p for p,x in e.items() if m[x-1]>0}
    if not inner.solve(assumptions=[sel[p] if p in on else -sel[p] for p in e]):
        E=sorted(on|{p for p,b in fixed.items() if b}); found.append(E); outer.add_clause([-e[p] for p in on]+[e[p] for p in e if p not in on])
        if len(found)>=20: st='FOUND (stopped at 20)'; break
        continue
    mm=inner.get_model(); phi={v:next(k for k in range(7) if mm[y[v,k]-1]>0) for v in V}
    outer.add_clause([x for (a,b),x in e.items() if phi[a]==phi[b]]); it+=1
    if it%2000==0: print(it, round(time.time()-t0), flush=True)
if found and st=='NONE': st='FOUND'
json.dump(dict(status=st,iterations=it,seconds=round(time.time()-t0,1),found=found),open(sys.argv[2],'w')); print(st,it,len(found))
