
# X = 15 vertices carrying the 5-cycle of triangles plus a set F of extra edges (a matching between triangles two
# apart). Vertices on F, and the vertices listed in "free", have no outside neighbour; every other vertex has one
# forbidden colour. Question for each case: is there a forbidden-colour map with no proper 8-colouring avoiding it?
import itertools, random, time, json, sys
from pysat.solvers import Cadical153, Glucose4
V=[(i,a) for i in range(5) for a in range(3)]; idx={v:k for k,v in enumerate(V)}; n=15
E0=sorted({(idx[x],idx[y]) for x in V for y in V if x<y and (x[0]==y[0] or (x[0]-y[0])%5 in (1,4))})
NE=sorted({(idx[x],idx[y]) for x in V for y in V if x<y and (x[0]-y[0])%5 in (2,3)})
y=lambda v,k: 1+v*8+k; x=lambda v,k: 1+v*8+k
def case(F, free, require_nonconstant=False):
    inner=Cadical153()
    for v in range(n): inner.add_clause([y(v,k) for k in range(8)])
    for u,v in E0+list(F):
        for k in range(8): inner.add_clause([-y(u,k),-y(v,k)])
    fr=set(free)|{v for e in F for v in e}; con=[v for v in range(n) if v not in fr]
    outer=Glucose4()
    for v in con:
        outer.add_clause([x(v,k) for k in range(8)])
        for k in range(8):
            for l in range(k+1,8): outer.add_clause([-x(v,k),-x(v,l)])
    for i,v in enumerate(con):                      # colours interchangeable: first use in order
        for k in range(1,8): outer.add_clause([-x(v,k)]+[x(u,k-1) for u in con[:i]])
    if require_nonconstant:
        for k in range(8): outer.add_clause([-x(v,k) for v in con])
    it=0
    while outer.solve():
        m=outer.get_model(); c={v:next(k for k in range(8) if m[x(v,k)-1]>0) for v in con}
        if inner.solve(assumptions=[-y(v,c[v]) for v in con]):
            mm=inner.get_model(); outer.add_clause([x(v,next(k for k in range(8) if mm[y(v,k)-1]>0)) for v in con]); it+=1
        else:
            inner.delete(); outer.delete(); return c
    inner.delete(); outer.delete(); return None
res=dict(bad=[]); t0=time.time()
def run(tag, F, free, nc=False):
    b=case(F,free,nc); res[tag]=res.get(tag,0)+1
    if b is not None: res['bad'].append([tag,[list(e) for e in F],list(free),{str(k):v for k,v in b.items()}])
run('induced, all 15 have an outside neighbour, not constant', [], [], True)
for v in range(n): run('no extra edge, one vertex free', [], [v])
for e in NE: run('one extra edge', [e], [])
for e,f in itertools.combinations(NE,2):
    if len(set(e)|set(f))==4: run('two extra edges', [e,f], [])
random.seed(1)
for _ in range(400):
    k=random.randint(3,7); F=[]; used=set(); es=NE[:]; random.shuffle(es)
    for e in es:
        if len(F)<k and not (set(e)&used): F.append(e); used|=set(e)
    run('random, 3 to 7 extra edges', F, [])
res['seconds']=round(time.time()-t0,1); json.dump(res,open(sys.argv[1],'w')); print(res)
