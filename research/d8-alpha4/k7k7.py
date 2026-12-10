# Vertex-critical Q, chi=Delta=8, omega<=7, alpha<=A, containing two disjoint K7s: K=0..6 and K'=7..13.
# Optional LMIN on K (number of degree-7 vertices in K). CEGAR with lazy K8 / local d1 / colouring cuts.
import os,sys,itertools,json,time,networkx as nx
from pysat.solvers import Cadical153
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); import fastq
N=int(sys.argv[1]); A=int(sys.argv[2]); LMIN=int(os.environ.get('LMIN','0'))
CAP=float(os.environ.get('PATCAP','1e9'))
K1=list(range(7)); K2=list(range(7,14)); X=list(range(14,N))
pool=IDPool(); S=Cadical153(); E={}; TR=pool.id('T'); S.add_clause([TR])
for u,v in itertools.combinations(range(N),2):
    E[u,v]=E[v,u]=(TR if (v<7 or (u>=7 and v<14)) else pool.id((u,v)))
for x in range(N):
    L=[E[x,y] for y in range(N) if y!=x]
    for c in CardEnc.atleast(L,7,vpool=pool,encoding=EncType.seqcounter).clauses: S.add_clause(c)
    for c in CardEnc.atmost(L,8,vpool=pool,encoding=EncType.seqcounter).clauses: S.add_clause(c)
if A<N:
    for q in itertools.combinations(range(N),A+1):
        lits=[E[a,b] for a,b in itertools.combinations(q,2)]
        if TR in lits: continue
        S.add_clause(lits)
if LMIN:
    HI=[]
    for i in K1:
        Lo=[E[i,u] for u in range(7,N)]; h=pool.id(('hi',i)); HI.append(h)
        for c in CardEnc.atmost(Lo,1,vpool=pool,encoding=EncType.seqcounter).clauses: S.add_clause([h]+c)
        for c in CardEnc.atleast(Lo,2,vpool=pool,encoding=EncType.seqcounter).clauses: S.add_clause([-h]+c)
    for c in CardEnc.atmost(HI,7-LMIN,vpool=pool,encoding=EncType.seqcounter).clauses: S.add_clause(c)
def lexleq(P,Q_,tag):
    prev=None
    for j,(x,y) in enumerate(zip(P,Q_)):
        S.add_clause([-x,y]+([-prev] if prev else []))
        e=pool.id(('eq',tag,j))
        if prev: S.add_clause([-e,prev])
        S.add_clause([-e,-x,y]); S.add_clause([-e,x,-y])
        base=[-prev] if prev else []
        S.add_clause(base+[x,y,e]); S.add_clause(base+[-x,-y,e]); prev=e
for grp in (K1,K2,X):
    for i,j in zip(grp,grp[1:]):
        cols=[c for c in range(N) if c not in grp]
        lexleq([E[i,c] for c in cols],[E[j,c] for c in cols],(i,j))
FR=fastq.Frame(N,E,TR,-TR); LC=fastq.LocalInv()
it=0; t0=time.time(); res='UNSAT'
while S.solve():
    if time.time()-t0>CAP: res='TIMEOUT'; break
    it+=1; M=set(l for l in S.get_model() if l>0); adj=FR.build(M)
    K=fastq.find_clique(adj,8)
    if K: S.add_clause([-E[x,y] for x,y in itertools.combinations(K,2) if E[x,y]!=TR]); continue
    bad=LC.bad(adj)
    for v,Nv in bad:
        lits=[-E[v,u] for u in Nv]
        for p_,q_ in itertools.combinations(Nv,2): lits.append(-E[p_,q_] if (adj[p_]>>q_)&1 else E[p_,q_])
        S.add_clause([l for l in lits if l!=-TR])
    if bad: continue
    col=fastq.colour(adj,7,{c:c for c in range(7)})
    if col is None:
        Q=nx.Graph(); Q.add_nodes_from(range(N)); Q.add_edges_from((u,v) for u in range(N) for v in fastq.bits(adj[u]) if v>u)
        print('FOUND',nx.to_graph6_bytes(Q,header=False).decode().strip(),flush=True); res='FOUND'; break
    S.add_clause([E[u,v] for u,v in itertools.combinations(range(N),2) if col[u]==col[v] and E[u,v]!=TR])
    if it%5000==0: print('it',it,round(time.time()-t0),flush=True)
print(N,A,'LMIN',LMIN,res,it,round(time.time()-t0,1),flush=True)
