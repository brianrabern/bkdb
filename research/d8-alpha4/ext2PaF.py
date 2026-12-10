# Theorem F, K7 case: vertex-critical Q (deg 7..8), chi>=8, omega<=7, alpha<=3, containing a K7 (0..6) and an
# independent triple S (last 3 vertices) disjoint from it. Split on the K7-S adjacency pattern (each K7 vertex sees
# <=2 of S), up to symmetry; one CEGAR per pattern; resumable log.
import os,sys,itertools,json,time,networkx as nx
from pysat.solvers import Cadical153
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
import subprocess, fastq
LOC=os.environ.get('LOCDIR',os.path.join(os.path.dirname(os.path.abspath(__file__)),'local'))
FORB8=json.load(open(LOC+'/forb.json'))['forb']; FORB7=json.load(open(LOC+'/forb7.json'))['forb7']
USELOCAL=int(os.environ.get('LOCAL','1'))
LC=fastq.LocalInv(); KCUT=int(os.environ.get('KCUT','0'))
def canon_many(gs):
    p=subprocess.run([LOC+'/labelg','-q'],input='\n'.join(gs)+'\n',capture_output=True,text=True); return p.stdout.split()
N=int(sys.argv[1]); LOG=sys.argv[2]; A=int(sys.argv[3]); OMC=8; KC=int(os.environ.get('KC','7'))
SS=list(range(N-A,N)); X=list(range(7,N-A))
TYPES=[t for r in (1,2) for t in itertools.combinations(range(A),r)]
def canon(p):
    best=None
    for perm in itertools.permutations(range(A)):
        q=tuple(sorted(tuple(sorted(perm[i] for i in t)) for t in p))
        if best is None or q<best: best=q
    return best
pats=sorted(set(canon(p) for p in itertools.combinations_with_replacement(TYPES,7)))
def colk(Q):
    T=Cadical153(); xv=lambda v,c:KC*v+c+1
    for v in range(N): T.add_clause([xv(v,c) for c in range(KC)])
    for u,v in Q.edges():
        for c in range(KC): T.add_clause([-xv(u,c),-xv(v,c)])
    for c in range(7): T.add_clause([xv(c,c)])
    r=T.solve(); m=set(l for l in T.get_model() if l>0) if r else None; T.delete()
    return {v:next(c for c in range(KC) if xv(v,c) in m) for v in range(N)} if r else None
def run(p):
    pool=IDPool(); S=Cadical153(); E={}; TR=pool.id('T'); FA=pool.id('F'); S.add_clause([TR]); S.add_clause([-FA])
    for u,v in itertools.combinations(range(N),2):
        if v<7: E[u,v]=E[v,u]=TR
        elif u in SS and v in SS: E[u,v]=E[v,u]=FA
        elif u<7 and v in SS: E[u,v]=E[v,u]=(TR if (v-(N-A)) in p[u] else FA)
        else: E[u,v]=E[v,u]=pool.id((u,v))
    for x in range(N):
        L=[E[x,y] for y in range(N) if y!=x]
        for c in CardEnc.atleast(L,7,vpool=pool,encoding=EncType.seqcounter).clauses: S.add_clause(c)
        for c in CardEnc.atmost(L,8,vpool=pool,encoding=EncType.seqcounter).clauses: S.add_clause(c)
    for q in itertools.combinations(range(N),A+1):
        lits=[E[x,y] for x,y in itertools.combinations(q,2)]
        if TR in lits: continue
        S.add_clause([l for l in lits if l!=FA])
    if os.environ.get('LMIN') or os.environ.get('LMAX'):
        HI=[]
        for i in range(7):
            Lo=[E[i,u] for u in range(7,N)]; h=pool.id(('hi',i)); HI.append(h)
            for c in CardEnc.atmost(Lo,1,vpool=pool,encoding=EncType.seqcounter).clauses: S.add_clause([h]+c)
            for c in CardEnc.atleast(Lo,2,vpool=pool,encoding=EncType.seqcounter).clauses: S.add_clause([-h]+c)
        if os.environ.get('LMIN'):
            for c in CardEnc.atmost(HI,7-int(os.environ['LMIN']),vpool=pool,encoding=EncType.seqcounter).clauses: S.add_clause(c)
        if os.environ.get('LMAX'):
            for c in CardEnc.atleast(HI,7-int(os.environ['LMAX']),vpool=pool,encoding=EncType.seqcounter).clauses: S.add_clause(c)
    def lexleq(A,B,tag):
        prev=None
        for j,(x,y) in enumerate(zip(A,B)):
            S.add_clause([-x,y]+([-prev] if prev else []))
            e=pool.id(('eq',tag,j))
            if prev: S.add_clause([-e,prev])
            S.add_clause([-e,-x,y]); S.add_clause([-e,x,-y])
            base=[-prev] if prev else []
            S.add_clause(base+[x,y,e]); S.add_clause(base+[-x,-y,e]); prev=e
    for i,j in zip(X,X[1:]):
        cols=[c for c in range(N) if c not in (i,j)]
        lexleq([E[i,c] for c in cols],[E[j,c] for c in cols],(i,j))
    for i in range(6):   # K7 vertices with identical S-rows are interchangeable
        if p[i]==p[i+1]:
            cols=[c for c in X]
            lexleq([E[i,c] for c in cols],[E[i+1,c] for c in cols],('k',i))
    it=0; t0=time.time(); CAP=float(os.environ.get('PATCAP','1e9'))
    FR=fastq.Frame(N,E,TR,FA)
    while S.solve():
        if time.time()-t0>CAP: return ('TIMEOUT',it,round(time.time()-t0,1))
        it+=1; m=S.get_model(); M=set(l for l in m if l>0)
        adj=FR.build(M)
        K=fastq.find_clique(adj,OMC)
        if K:
            S.add_clause([-E[x,y] for x,y in itertools.combinations(K,2) if E[x,y]!=TR]); continue
        if USELOCAL:
            bad=LC.bad(adj)
            for v,Nv in bad:
                lits=[-E[v,u] for u in Nv]
                for p_,q_ in itertools.combinations(Nv,2): lits.append(-E[p_,q_] if (adj[p_]>>q_)&1 else E[p_,q_])
                S.add_clause([l for l in lits if l not in (-TR,FA)])
            if bad: continue
        col=fastq.colour(adj,KC,{c:c for c in range(7)})
        if col is None:
            Q=nx.Graph(); Q.add_nodes_from(range(N)); Q.add_edges_from((u,v) for u in range(N) for v in fastq.bits(adj[u]) if v>u)
            return ('FOUND',it,nx.to_graph6_bytes(Q,header=False).decode().strip())
        if KCUT:
            Kv=list(range(7)); out=[u for u in range(7,N)]
            cl=[E[u,v] for u,v in itertools.combinations(out,2) if col[u]==col[v] and E[u,v]!=FA]
            y={}
            for i in Kv:
                for c in range(KC):
                    lits=[E[i,u] for u in out if col[u]==c and E[i,u]!=FA]
                    if TR in lits: y[i,c]=TR; continue
                    if not lits: y[i,c]=None; continue
                    yv=pool.id(); S.add_clause([-yv]+lits); y[i,c]=yv
            for c in range(KC):
                if any(y[i,c] is None for i in Kv): continue
                b=pool.id(); cl.append(b)
                for i in Kv:
                    if y[i,c]!=TR: S.add_clause([-b,y[i,c]])
            for c,d in itertools.combinations(range(KC),2):
                z={}
                for i in Kv:
                    if y[i,c] is None or y[i,d] is None: z[i]=None; continue
                    zv=pool.id(); z[i]=zv
                    for yy in (y[i,c],y[i,d]):
                        if yy!=TR: S.add_clause([-zv,yy])
                if sum(z[i] is None for i in Kv)>1: continue
                w=pool.id(); cl.append(w)
                for i,j in itertools.combinations(Kv,2):
                    S.add_clause([-w]+[z[t] for t in (i,j) if z[t] is not None])
            S.add_clause(cl)
        else:
            S.add_clause([E[u,v] for u,v in itertools.combinations(range(N),2) if col[u]==col[v] and E[u,v]!=FA])
    return ('UNSAT',it,round(time.time()-t0,1))
if os.environ.get('PAT'): pats=[tuple(tuple(t) for t in json.loads(os.environ['PAT']))]
done=set()
if os.path.exists(LOG):
    for l in open(LOG): done.add(tuple(tuple(t) for t in json.loads(l)['p']))
SH=os.environ.get('SHARD')
if SH:
    i0,m0=map(int,SH.split('/')); pats=[q for j,q in enumerate(pats) if j%m0==i0]
print('patterns',len(pats),flush=True)
import multiprocessing as mp
def _w(p,q): q.put(run(p))
if not os.environ.get('RETRY') and os.path.exists(LOG+'.timeout'):
    for l in open(LOG+'.timeout'): done.add(tuple(tuple(t) for t in json.loads(l)['p']))
HCAP=float(os.environ.get('PATCAP','1e9'))
for p in pats:
    if p in done: continue
    if os.environ.get('NOFORK'): r=run(p); print(p,r,flush=True); continue
    q=mp.Queue(); pr=mp.Process(target=_w,args=(p,q)); pr.start(); pr.join(HCAP+5)
    if pr.is_alive(): pr.kill(); pr.join(); r=('TIMEOUT',-1,HCAP)
    else: r=q.get()
    print(p,r,flush=True)
    open(LOG+('.timeout' if r[0]=='TIMEOUT' else ''),'a').write(json.dumps({'p':p,'r':list(r)})+'\n')
print('DONE',flush=True)
