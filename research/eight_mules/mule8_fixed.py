
# Graphs on n vertices with all degrees 7 or 8, no 8-clique, not 7-colourable, containing a fixed subgraph:
# mode K7: vertices 0..6 form a 7-clique.   mode W: vertices 0..3 a 4-clique joined to a 5-cycle on 4..8
# (the 4-clique vertices then have degree 8, so no further neighbours; the 5-cycle is induced or not, both allowed
# except that chords would be extra edges, which are left as unknowns).
import itertools, json, sys, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
n=int(sys.argv[1]); mode=sys.argv[2]; TL=float(sys.argv[3]); V=range(n); t0=time.time(); fixed={}
key=lambda a,b:(min(a,b),max(a,b))
if mode=='K7':
    for a,b in itertools.combinations(range(7),2): fixed[a,b]=True
    pre=list(range(7))
else:
    for a,b in itertools.combinations(range(4),2): fixed[a,b]=True
    for a in range(4):
        for b in range(4,9): fixed[a,b]=True
        for b in range(9,n): fixed[a,b]=False
    for i in range(5): fixed[key(4+i,4+(i+1)%5)]=True
    pre=list(range(4))
nv=[0]; e={}
for a,b in itertools.combinations(V,2):
    if (a,b) not in fixed: nv[0]+=1; e[a,b]=nv[0]
outer=Cadical153()
for v in V:
    lits=[e[key(v,u)] for u in V if u!=v and key(v,u) in e]; base=sum(1 for u in V if u!=v and fixed.get(key(v,u)))
    if base>8: raise SystemExit('bad')
    enc=CardEnc.atmost(lits=lits,bound=8-base,top_id=nv[0],encoding=EncType.seqcounter); nv[0]=max(nv[0],enc.nv); [outer.add_clause(c) for c in enc.clauses]
    if lits and 7-base>0:
        enc=CardEnc.atleast(lits=lits,bound=7-base,top_id=nv[0],encoding=EncType.seqcounter); nv[0]=max(nv[0],enc.nv); [outer.add_clause(c) for c in enc.clauses]
for A in itertools.combinations(V,8):
    prs=[key(a,b) for a,b in itertools.combinations(A,2)]
    if any(fixed.get(p) is False for p in prs): continue
    outer.add_clause([-e[p] for p in prs if p in e])
iv=[0]
def inew(): iv[0]+=1; return iv[0]
y={(v,k):inew() for v in V for k in range(7)}; sel={p:inew() for p in e}
inner=Cadical153()
for v in V:
    inner.add_clause([y[v,k] for k in range(7)])
    for k in range(7):
        for l in range(k+1,7): inner.add_clause([-y[v,k],-y[v,l]])
for i,q in enumerate(pre): inner.add_clause([y[q,i]])
for (a,b),bb in fixed.items():
    if bb:
        for k in range(7): inner.add_clause([-y[a,k],-y[b,k]])
for (a,b),s in sel.items():
    for k in range(7): inner.add_clause([-s,-y[a,k],-y[b,k]])
it=0; found=[]; st='NONE'
while True:
    if time.time()-t0>TL: st='UNDECIDED (time)'; break
    if not outer.solve(): break
    m=outer.get_model(); on={p for p,x in e.items() if m[x-1]>0}
    if not inner.solve(assumptions=[sel[p] if p in on else -sel[p] for p in e]):
        found.append(sorted(on|{p for p,b in fixed.items() if b})); outer.add_clause([-e[p] for p in on]+[e[p] for p in e if p not in on])
        if len(found)>=20: st='FOUND (stopped at 20)'; break
        continue
    mm=inner.get_model(); phi={v:next(k for k in range(7) if mm[y[v,k]-1]>0) for v in V}
    outer.add_clause([x for (a,b),x in e.items() if phi[a]==phi[b]]); it+=1
    if it%5000==0: print(it, round(time.time()-t0), flush=True)
if found and st=='NONE': st='FOUND'
json.dump(dict(n=n,mode=mode,status=st,iterations=it,seconds=round(time.time()-t0,1),found=found),open(sys.argv[4],'w')); print(st,it,len(found))
