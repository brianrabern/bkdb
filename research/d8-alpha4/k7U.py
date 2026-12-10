# K7 case with at most one low K-vertex (l<=1): vertex-critical Q, chi=Delta=8, omega<=7, alpha<=A, K=0..6 a K7,
# all K-H edges fixed by a configuration (O-sets of K vertices on U=7..7+|U|-1), Y = rest of H.
# usage: python3 k7U.py N A L LOG   (L in {0,1}); env PATCAP, SHARD=i/m, RETRY
import os,sys,itertools,json,time,networkx as nx
from pysat.solvers import Cadical153
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); import fastq
N=int(sys.argv[1]); A=int(sys.argv[2]); LL=sys.argv[3]; LOG=sys.argv[4]
CFG=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'k7cfg.json')))[LL]
LC=fastq.LocalInv(); NOK7H=int(os.environ.get('NOK7H','0')); BAL=int(os.environ.get('BAL','0'))
def run(cfg):
    nu=1+max(u for e in cfg for u in e)
    if 7+nu>N: return ('SKIP',0,0)
    U=list(range(7,7+nu)); Y=list(range(7+nu,N))
    pool=IDPool(); S=Cadical153(); E={}; TR=pool.id('T'); FA=pool.id('F'); S.add_clause([TR]); S.add_clause([-FA])
    for u,v in itertools.combinations(range(N),2):
        if v<7: E[u,v]=E[v,u]=TR
        elif u<7: E[u,v]=E[v,u]=(TR if (v-7) in cfg[u] else FA)
        else: E[u,v]=E[v,u]=pool.id((u,v))
    for x in range(N):
        L=[E[x,y] for y in range(N) if y!=x]
        for c in CardEnc.atleast(L,7,vpool=pool,encoding=EncType.seqcounter).clauses: S.add_clause(c)
        for c in CardEnc.atmost(L,8,vpool=pool,encoding=EncType.seqcounter).clauses: S.add_clause(c)
    if A<N:
        for q in itertools.combinations(range(N),A+1):
            lits=[E[a,b] for a,b in itertools.combinations(q,2)]
            if TR in lits: continue
            S.add_clause([l for l in lits if l!=FA])
    def lexleq(P,Q_,tag):
        prev=None
        for j,(x,y) in enumerate(zip(P,Q_)):
            S.add_clause([-x,y]+([-prev] if prev else []))
            e=pool.id(('eq',tag,j))
            if prev: S.add_clause([-e,prev])
            S.add_clause([-e,-x,y]); S.add_clause([-e,x,-y])
            base=[-prev] if prev else []
            S.add_clause(base+[x,y,e]); S.add_clause(base+[-x,-y,e]); prev=e
    for i,j in zip(Y,Y[1:]):
        cols=[c for c in range(7,N) if c not in (i,j)]
        lexleq([E[i,c] for c in cols],[E[j,c] for c in cols],(i,j))
    kn={u:frozenset(i for i in range(7) if (u-7) in cfg[i]) for u in U}
    for i,j in itertools.combinations(U,2):
        if kn[i]==kn[j]:
            cols=[c for c in range(7,N) if c not in (i,j)]
            lexleq([E[i,c] for c in cols],[E[j,c] for c in cols],('u',i,j))
    FR=fastq.Frame(N,E,TR,FA); it=0; t0=time.time(); CAP=float(os.environ.get('PATCAP','1e9'))
    while S.solve():
        if time.time()-t0>CAP: return ('TIMEOUT',it,round(time.time()-t0,1))
        it+=1; M=set(l for l in S.get_model() if l>0); adj=FR.build(M)
        K=fastq.find_clique(adj,8)
        if K: S.add_clause([-E[x,y] for x,y in itertools.combinations(K,2) if E[x,y]!=TR]); continue
        if NOK7H:
            hm=((1<<N)-1)^127; adjH=[(a&hm) if i>=7 else 0 for i,a in enumerate(adj)]
            K7=fastq.find_clique([a if i>=7 else 0 for i,a in enumerate(adjH)],7)
            if K7 and min(K7)>=7:
                S.add_clause([-E[x,y] for x,y in itertools.combinations(K7,2)]); continue
        bad=LC.bad(adj)
        for v,Nv in bad:
            lits=[-E[v,u] for u in Nv]
            for p_,q_ in itertools.combinations(Nv,2): lits.append(-E[p_,q_] if (adj[p_]>>q_)&1 else E[p_,q_])
            S.add_clause([l for l in lits if l not in (-TR,FA)])
        if bad: continue
        col=(fastq.colour_min(adj,7,{c:c for c in range(7)},list(range(7,N))) if BAL else fastq.colour(adj,7,{c:c for c in range(7)}))
        if col is None:
            Q=nx.Graph(); Q.add_nodes_from(range(N)); Q.add_edges_from((u,v) for u in range(N) for v in fastq.bits(adj[u]) if v>u)
            return ('FOUND',it,nx.to_graph6_bytes(Q,header=False).decode().strip())
        S.add_clause([E[u,v] for u,v in itertools.combinations(range(N),2) if col[u]==col[v] and E[u,v] not in (FA,TR)])
    return ('UNSAT',it,round(time.time()-t0,1))
done=set()
for f in (LOG,)+(() if os.environ.get('RETRY') else (LOG+'.timeout',)):
    if os.path.exists(f):
        for l in open(f): done.add(json.dumps(json.loads(l)['c']))
idx=list(range(len(CFG)))
SH=os.environ.get('SHARD')
if SH:
    a,m=map(int,SH.split('/')); idx=[i for i in idx if i%m==a]
if os.environ.get('ONLY'): idx=[int(x) for x in os.environ['ONLY'].split(',')]
import multiprocessing as mp
def _w(c,q): q.put(run(c))
HC=float(os.environ.get('PATCAP','1e9'))
print('configs',len(idx),flush=True)
for i in idx:
    c=[tuple(e) for e in CFG[i]]; key=json.dumps([list(e) for e in c])
    if key in done: continue
    if os.environ.get('NOFORK'): r=run(c)
    else:
        q=mp.Queue(); pr=mp.Process(target=_w,args=(c,q)); pr.start(); pr.join(HC+5)
        if pr.is_alive(): pr.kill(); pr.join(); r=('TIMEOUT',-1,HC)
        else: r=q.get()
    print(i,c,r,flush=True)
    if r[0]=='SKIP': continue
    open(LOG+('.timeout' if r[0]=='TIMEOUT' else ''),'a').write(json.dumps({'c':[list(e) for e in c],'r':list(r)})+'\n')
print('DONE',flush=True)
