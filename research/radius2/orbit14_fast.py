# Orbit-CEGAR: m = c*r blocks in c classes, rotation of order r acting within each class.
# Edge orbits under the rotation are the variables.  Finds: cross-degree <= D, <= PER per foreign block,
# omega <= k (lazy), and NO independent transversal.
import itertools, sys, time, os, collections, networkx as nx
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
k,D,c,r,TL=[int(x) for x in sys.argv[1:6]]; PER=int(sys.argv[6]) if len(sys.argv)>6 else 3
CL=int(sys.argv[7]) if len(sys.argv)>7 else 1
m=c*r; blk=lambda s,i:s*r+i
V=[(B,a) for B in range(m) for a in range(k)]
def rot(v): B,a=v; s,i=divmod(B,r); return (blk(s,(i+1)%r),a)
pool=IDPool(); orb={}; reps={}
def canon(u,v):
    best=None; x,y=u,v
    for t in range(r):
        p=tuple(sorted([x,y]))
        if best is None or p<best: best=p
        x,y=rot(x),rot(y)
    return best
for u,v in itertools.combinations(V,2):
    if u[0]==v[0]: continue
    cp=canon(u,v)
    if cp not in orb: orb[cp]=pool.id(('o',cp))
    reps[(u,v)]=orb[cp]
def L(u,v): return reps[(u,v)] if (u,v) in reps else reps[(v,u)]
S=Cadical153()
def add(cs):
    for cl in cs: S.add_clause(cl)
# degree constraints on one representative block per class (others follow by symmetry)
for s in range(c):
    B=blk(s,0)
    for a in range(k):
        u=(B,a); inc=[]
        for w in V:
            if w[0]==B: continue
            f=pool.id(('f',u,w)); o=L(u,w); S.add_clause([-f,o]); S.add_clause([f,-o]); inc.append(f)
        add(CardEnc.equals(inc,D,vpool=pool,encoding=EncType.seqcounter).clauses)
        for B2 in range(m):
            if B2==B: continue
            loc=[pool.id(('f',u,(B2,b))) for b in range(k)]
            add(CardEnc.atmost(loc,PER,vpool=pool,encoding=EncType.seqcounter).clauses)
# ---- Two-Block Lemma (proved): at most PAIRCAP edges between any two blocks ----
PAIRCAP=int(os.environ.get('PAIRCAP','7'))
for B1,B2 in itertools.combinations(range(m),2):
    ind=[]
    for a1 in range(k):
        for a2 in range(k):
            o=L((B1,a1),(B2,a2)); f=pool.id(('pc',B1,a1,B2,a2)); S.add_clause([-f,o]); S.add_clause([f,-o]); ind.append(f)
    add(CardEnc.atmost(ind,PAIRCAP,vpool=pool,encoding=EncType.seqcounter).clauses)
# ---- symmetry breaking: value permutations within class 0 (applied to all class-0 blocks) ----
partners=[w for w in V if w[0]!=blk(0,0)]
def row(a): return [L((blk(0,0),a),w) for w in partners]
def lex_geq(x,y,tag):
    e=[pool.id(('lex',tag,i)) for i in range(len(x)+1)]
    S.add_clause([e[0]])
    for i,(xi,yi) in enumerate(zip(x,y)):
        S.add_clause([-e[i],xi,-yi])
        S.add_clause([-e[i],xi,yi,e[i+1]]); S.add_clause([-e[i],-xi,-yi,e[i+1]])
SYM=int(os.environ.get('SYM','1'))
if SYM:
    for a in range(k-1): lex_geq(row(a),row(a+1),('c0',a))

import subprocess as _sp
_KP=_sp.Popen(['./killer_small','60'],stdin=_sp.PIPE,stdout=_sp.PIPE,text=True,bufsize=1)
def find_reducible(G, tlimit=60):
    H=nx.Graph(); H.add_nodes_from(range(m*k))
    for x,z in G.edges(): H.add_edge(x[0]*k+x[1], z[0]*k+z[1])
    g6s=nx.to_graph6_bytes(H,header=False).decode().strip()
    _KP.stdin.write(g6s+'\n'); _KP.stdin.flush(); o=_KP.stdout.readline().split()
    if not o: return 'TIMEOUT'
    if o[0]=='HIT': return [divmod(int(x),k) for x in o[1:]]
    if o[0]=='NONE': return None
    return 'TIMEOUT'

def build(mod):
    G=nx.Graph(); G.add_nodes_from(V)
    for B in range(m): G.add_edges_from(itertools.combinations([(B,a) for a in range(k)],2))
    for (u,v),o in reps.items():
        if o in mod: G.add_edge(u,v)
    return G
import json,os
ST=f'proofsym_k{k}_D{D}_c{c}_r{r}_P{PER}_C{CL}_R{os.environ.get("KRIM","6")}_PC{os.environ.get("PAIRCAP","7")}.json'
saved=json.load(open(ST)) if os.path.exists(ST) else []
LOG=ST+'.append'
if os.path.exists(LOG):
    for line in open(LOG):
        line=line.strip()
        if line:
            try: saved.append(json.loads(line))
            except Exception: pass
_LOGF=open(LOG,'a')
inv={v:kk for kk,v in orb.items()}
for cl in saved: S.add_clause([ (1 if sg>0 else -1)*orb[tuple(map(tuple,cp))] for sg,cp in cl])
print(f'resumed {len(saved)} clauses',flush=True)
_NSAVE=[0]
def _atomic(x, force=False):
    _NSAVE[0]+=1
    if not force and _NSAVE[0]%int(os.environ.get('CONSOLIDATE','400')): _LOGF.flush(); return
    _LOGF.flush()
    json.dump(x,open(ST+'.tmp','w')); os.replace(ST+'.tmp',ST)
    open(LOG,'w').close()
def rec(lits):
    item=[[1 if l>0 else -1,[list(x) for x in inv[abs(l)]]] for l in lits]
    saved.append(item); _LOGF.write(json.dumps(item)+'\n')
FOUND={}; NKILL=[0]
from networkx.algorithms.isomorphism import GraphMatcher
LIB=[]
def _lib_add(H):
    for H2 in LIB:
        if H2.number_of_nodes()==H.number_of_nodes() and H2.number_of_edges()==H.number_of_edges() and nx.is_isomorphic(H,H2): return
    LIB.append(H)
if os.path.exists('killers.txt'):
    for line in open('killers.txt'):
        p=line.split()
        if p: _lib_add(nx.from_graph6_bytes(p[0].encode()))
print(f'killer library: {len(LIB)} classes',flush=True)
def multikill(G, tcap=float(os.environ.get('MKT','8')), cap=int(os.environ.get('MKCAP','300'))):
    t1=time.time(); seen=set(); n=0
    for H in LIB:
        if time.time()-t1>tcap or n>=cap: break
        for mp in GraphMatcher(G,H).subgraph_isomorphisms_iter():
            Sv=frozenset(mp)
            if Sv in seen: continue
            seen.add(Sv)
            cl=[]
            for x,z in itertools.combinations(sorted(Sv),2):
                if x[0]==z[0]: continue
                cl.append(-L(x,z) if G.has_edge(x,z) else L(x,z))
            cl=list(set(cl))
            if cl: S.add_clause(cl); rec(cl); n+=1
            if n>=cap or time.time()-t1>tcap: break
    return n
t0=time.time(); it=0; nb=0
while time.time()-t0<TL:
    if not S.solve(): print(f"k={k} D={D} classes={c} r={r} (m={m}): UNSAT",flush=True); break
    mod=set(l for l in S.get_model() if l>0); G=build(mod); it+=1
    if CL:
        big=[q for q in nx.find_cliques(G) if len(q)>k]
        if big:
            q=big[0][:k+1]; cl=list({-L(x,y) for x,y in itertools.combinations(q,2) if x[0]!=y[0]}); S.add_clause(cl); rec(cl); continue
    KR=int(os.environ.get('KRIM','6'))
    badrim=None
    for v in G:
        N=list(G[v]); cr=[(x,z) for x,z in itertools.combinations(N,2) if x[0]!=z[0] and G.has_edge(x,z)]
        if len(cr)>KR: badrim=(v,N,cr); break
    if badrim:
        v,N,cr=badrim
        cl=set()
        for w in N:
            if w[0]!=v[0]: cl.add(-L(v,w))
        for x,z in cr[:KR+1]: cl.add(-L(x,z))
        cl=list(cl); S.add_clause(cl); rec(cl); continue
    p=IDPool(); y=lambda v:p.id(v); R=Cadical153()
    for B in range(m): R.add_clause([y((B,a)) for a in range(k)])
    for u,v in G.edges(): R.add_clause([-y(u),-y(v)])
    if not R.solve():
        print(f"k={k} D={D} classes={c} r={r} (m={m}): TRANSVERSAL-FREE after {it} iters",flush=True)
        print("  max clique",max(len(q) for q in nx.find_cliques(G)),"| cross-degrees",sorted(set(sum(1 for w in G[v] if w[0]!=v[0]) for v in G)))
        H=nx.convert_node_labels_to_integers(G,ordering='sorted'); g6=nx.to_graph6_bytes(H,header=False).decode().strip()
        import subprocess
        out=subprocess.run(['./mulefilter'],input=g6+'\n',capture_output=True,text=True).stdout.strip().split(' ',1)[1]
        S3=find_reducible(G)
        if S3=='TIMEOUT':
            open(f'pending_c{c}_r{r}.g6','a').write(g6+'\n'); NKILL[0]+=0
            S.add_clause([-o for o in orb.values() if o in mod]+[o for o in orb.values() if o not in mod])
            print("  candidate parked (radius-2 check timed out) -> pending file",flush=True); continue
        if S3 is not None:
            cl=[]
            for x,z in itertools.combinations(S3,2):
                if x[0]==z[0]: continue
                cl.append(-L(x,z) if G.has_edge(x,z) else L(x,z))
            cl=list(set(cl)); S.add_clause(cl); rec(cl); NKILL[0]+=1
            # images under uniform value permutations of one class (sound: same abstract induced pattern, other positions)
            for cls_ in range(c):
                for perm in itertools.permutations(range(k)):
                    if perm==tuple(range(k)): continue
                    mp=lambda x: (x[0],perm[x[1]]) if x[0]//r==cls_ else x
                    cl2=set()
                    for x,z in itertools.combinations(S3,2):
                        if x[0]==z[0]: continue
                        lit_=L(mp(x),mp(z)); cl2.add(-lit_ if G.has_edge(x,z) else lit_)
                    cl2=list(cl2); S.add_clause(cl2); rec(cl2)
            _atomic(saved)
            Hk=nx.convert_node_labels_to_integers(G.subgraph(S3)); kg=nx.to_graph6_bytes(Hk,header=False).decode().strip()
            _lib_add(Hk); nmk=multikill(G)
            open('killers.txt','a').write(f"{kg} n={Hk.number_of_nodes()} e={Hk.number_of_edges()} blocks={sorted(collections.Counter(x[0] for x in S3).values())}\n")
            print(f"  killed #{NKILL[0]}: config n={Hk.number_of_nodes()} e={Hk.number_of_edges()} block-split={sorted(collections.Counter(x[0] for x in S3).values())} +{nmk} library placements (t={time.time()-t0:.0f}s)",flush=True)
            continue
        print("  *** SURVIVOR: transversal-free, no reducible config spanning <=3 blocks. filter:",out,flush=True)
        print("  g6:",g6,flush=True); open(f'survivor_c{c}_r{r}.g6','a').write(g6+'\n'); break
    MULTI=int(os.environ.get('MULTI','40'))
    for _ in range(MULTI):
        rr=set(l for l in R.get_model() if l>0); T=[v for v in V if y(v) in rr]
        cl=list({L(x,y2) for x,y2 in itertools.combinations(T,2) if x[0]!=y2[0]}); S.add_clause(cl); rec(cl); nb+=1
        R.add_clause([-y(v) for v in T])
        if not R.solve(): break
    R.delete()
    if it%20==0: _LOGF.flush(); print(f"  it={it} blocks={nb} clauses={len(saved)} t={time.time()-t0:.0f}s",flush=True)
else: print(f"k={k} D={D} classes={c} r={r} (m={m}): timeout, {it} iters, {nb} transversal blocks, total clauses {len(saved)}",flush=True)
_atomic(saved,force=True)
