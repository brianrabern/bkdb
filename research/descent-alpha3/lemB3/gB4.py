# n=20, 8-regular residual. Work in G = complement of Q: 11-regular, K4-free (alpha(Q)<=3), alpha(G)<=6 (omega(Q)<=6).
# Anchor a triangle T={0,1,2} of G (= independent triple S of Q). Every other vertex has 1 or 2 G-nbrs in T.
# A = vertices with 2 T-nbrs (10), B = vertices with 1 T-nbr (7).
# USE_A=1 adds the derived lemma: A_T is triangle-free for every triangle T (eager for the anchor, lazy for others).
# Lazy cuts: K4 in G, independent 7-set in G, Q-triangle with >=TRI common Q-nbrs, Q 7-colourable.
import sys,os,itertools,networkx as nx,time
from pysat.solvers import Cadical153
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
import json,subprocess
LOC=os.environ.get('LOCDIR','/root/bk/local')
USELOCAL=int(os.environ.get('LOCAL','0'))
FORB8=FORB7={}
if USELOCAL: FORB8=json.load(open(LOC+'/forb.json'))['forb']; FORB7=json.load(open(LOC+'/forb7.json'))['forb7']
D7REQ=int(os.environ.get('D7REQ','1')); TLIM=float(os.environ.get('TLIM','0'))
def canon_many(gs):
    p=subprocess.run([LOC+'/labelg','-q'],input='\n'.join(gs)+'\n',capture_output=True,text=True); return p.stdout.split()
OMC=8
USE_A=int(sys.argv[1]); TRI=int(sys.argv[2]) if len(sys.argv)>2 else 6; KC=int(sys.argv[3]) if len(sys.argv)>3 else 7
N=int(sys.argv[4]); DLO,DHI=7,9   # Q-degrees (one heavy)
def patterns():
    res=set()
    for a12,a13,a23 in itertools.product(range(N),repeat=3):
        for b1,b2,b3 in itertools.product(range(N),repeat=3):
            z=N-3-(a12+a13+a23+b1+b2+b3)
            if z<0: continue
            gd=[2+a12+a13+b1,2+a12+a23+b2,2+a13+a23+b3]
            if not all(N-1-DHI<=g<=N-1-DLO for g in gd): continue
            pa={frozenset((0,1)):a12,frozenset((0,2)):a13,frozenset((1,2)):a23}; pb=[b1,b2,b3]
            forms=[(pa[frozenset((p[0],p[1]))],pa[frozenset((p[0],p[2]))],pa[frozenset((p[1],p[2]))],pb[p[0]],pb[p[1]],pb[p[2]]) for p in itertools.permutations(range(3))]
            res.add(min(forms)+(z,))
    return sorted(res)
def col7(Q,fixT):
    Tt=Cadical153(); xv=lambda v,c:KC*v+c+1
    for v in range(N): Tt.add_clause([xv(v,c) for c in range(KC)])
    for u,v in Q.edges():
        for c in range(KC): Tt.add_clause([-xv(u,c),-xv(v,c)])
    if fixT:
        for c in range(3): Tt.add_clause([xv(c,0)])
    else: Tt.add_clause([xv(0,0)])
    r=Tt.solve(); mm=set(l for l in Tt.get_model() if l>0) if r else None; Tt.delete()
    return {v:next(c for c in range(KC) if xv(v,c) in mm) for v in range(N)} if r else None
def run(p):
    a12,a13,a23,b1,b2,b3,z=p
    pool=IDPool(); S=Cadical153(); E={}; TR=pool.id('T'); FA=pool.id('F'); S.add_clause([TR]); S.add_clause([-FA])
    tn={}; i=3
    for pair,cnt in (((0,1),a12),((0,2),a13),((1,2),a23)):
        for _ in range(cnt): tn[i]=pair; i+=1
    for t,cnt in ((0,b1),(1,b2),(2,b3)):
        for _ in range(cnt): tn[i]=(t,); i+=1
    for _ in range(z): tn[i]=(); i+=1
    assert i==N
    for u,v in itertools.combinations(range(N),2):
        if v<3: E[u,v]=E[v,u]=TR
        elif u<3: E[u,v]=E[v,u]=(TR if u in tn[v] else FA)
        else: E[u,v]=E[v,u]=pool.id((u,v))
    for x in range(N):
        L=[E[x,y] for y in range(N) if y!=x]
        for c in CardEnc.atleast(L,N-1-DHI,vpool=pool,encoding=EncType.seqcounter).clauses: S.add_clause(c)
        for c in CardEnc.atmost(L,N-1-DLO,vpool=pool,encoding=EncType.seqcounter).clauses: S.add_clause(c)
    hv=[]
    for x in range(N):
        L=[E[x,y] for y in range(N) if y!=x]
        h=pool.id(('heavy',x)); hv.append(h)
        # h <-> G-degree <= N-10 (Q-degree 9)
        for c in CardEnc.atmost(L,N-10,vpool=pool,encoding=EncType.seqcounter).clauses: S.add_clause([-h]+c)
        for c in CardEnc.atleast(L,N-9,vpool=pool,encoding=EncType.seqcounter).clauses: S.add_clause([h]+c)
    for c in CardEnc.equals(hv,1,vpool=pool).clauses: S.add_clause(c)
    if D7REQ:   # Lemma B hypothesis: some vertex has Q-degree 7 (G-degree N-8)
        lv=[]
        for x in range(N):
            L=[E[x,y] for y in range(N) if y!=x]; l=pool.id(('light',x)); lv.append(l)
            for c in CardEnc.atleast(L,N-8,vpool=pool,encoding=EncType.seqcounter).clauses: S.add_clause([-l]+c)
        S.add_clause(lv)
    def lexleq(a,b,tag):
        prev=None
        for j,(x,y) in enumerate(zip(a,b)):
            S.add_clause([-x,y]+([-prev] if prev else []))
            e=pool.id(('eq',tag,j))
            if prev: S.add_clause([-e,prev])
            S.add_clause([-e,-x,y]); S.add_clause([-e,x,-y])
            base=[-prev] if prev else []
            S.add_clause(base+[x,y,e]); S.add_clause(base+[-x,-y,e]); prev=e
    for i in range(3,N-1):
        if tn[i]==tn[i+1]:
            cols=[c for c in range(N) if c not in (i,i+1)]
            lexleq([E[i,c] for c in cols],[E[i+1,c] for c in cols],i)
    it=0; t0=time.time()
    while S.solve():
        it+=1; M=set(l for l in S.get_model() if l>0)
        G=nx.Graph(); G.add_nodes_from(range(N))
        G.add_edges_from((u,v) for u,v in itertools.combinations(range(N),2) if E[u,v]==TR or (E[u,v]!=FA and E[u,v] in M))
        K=max(nx.find_cliques(G),key=len)
        if len(K)>=4:
            S.add_clause([-E[a,b] for a,b in itertools.combinations(K[:4],2) if E[a,b]!=TR]); continue
        Q=nx.complement(G)
        I=max(nx.find_cliques(Q),key=len)
        if len(I)>=OMC:
            S.add_clause([E[a,b] for a,b in itertools.combinations(I[:OMC],2) if E[a,b]!=FA]); continue
        cut=None
        if USE_A:
            for t in (c for c in nx.enumerate_all_cliques(G) if len(c)==3):
                Aset=[x for x in range(N) if x not in t and sum(G.has_edge(x,y) for y in t)==2]
                tri2=next((c for c in nx.enumerate_all_cliques(G.subgraph(Aset)) if len(c)==3),None)
                if tri2:
                    lits=[E[a,b] for a,b in itertools.combinations(t,2)]+[E[a,b] for a,b in itertools.combinations(tri2,2)]
                    lits+=[E[x,y] for x in tri2 for y in t if G.has_edge(x,y)]
                    cut=[-l for l in lits if l!=TR]; break
        if cut is None:
            for a,b,c in itertools.combinations(range(N),3):
                if Q.has_edge(a,b) and Q.has_edge(b,c) and Q.has_edge(a,c):
                    cn=set(Q[a])&set(Q[b])&set(Q[c])
                    if len(cn)>=TRI:
                        cn=sorted(cn)[:TRI]
                        lits=[E[a,b],E[b,c],E[a,c]]+[E[x,z] for x in (a,b,c) for z in cn]
                        cut=[l for l in lits if l!=FA]; break
        if cut is not None: S.add_clause(cut); continue
        if USELOCAL:
            hv_=[v for v in range(N) if Q.degree(v)==9]
            vs=[v for v in range(N) if Q.degree(v) in (7,8) and not any(Q.has_edge(v,w) or v==w for w in hv_)]
            gs=[nx.to_graph6_bytes(nx.convert_node_labels_to_integers(Q.subgraph(sorted(Q[v]))),header=False).decode().strip() for v in vs]
            cs=canon_many(gs); added=0
            for v,c in zip(vs,cs):
                if (FORB8 if Q.degree(v)==8 else FORB7).get(c,False):
                    Nv=sorted(Q[v]); lits=[E[v,u] for u in Nv]       # G-edges: v-u non-adjacent in Q <=> E (G-edge) true
                    for p,q in itertools.combinations(Nv,2): lits.append(E[p,q] if Q.has_edge(p,q) else -E[p,q])
                    S.add_clause([l for l in lits if l not in (FA,-TR)]); added+=1
            if added: continue
        col=col7(Q,True) or col7(Q,False)
        if col is None:
            return ('FOUND',it,nx.to_graph6_bytes(Q,header=False).decode().strip())
        S.add_clause([-E[u,v] for u,v in itertools.combinations(range(N),2) if col[u]==col[v] and E[u,v]!=TR])
        if it%2000==0: print('  it',it,'%.0fs'%(time.time()-t0),flush=True)
        if TLIM and time.time()-t0>TLIM: return ('TIMEOUT',it,'%.0fs'%(time.time()-t0))
    return ('UNSAT',it,'%.0fs'%(time.time()-t0))
P=patterns(); print('patterns',len(P),flush=True)
import ast
SK=set()
for f in os.environ.get('SKIP','').split(','):
    if f and os.path.exists(f):
        for l in open(f):
            if l.startswith('(') and 'UNSAT' in l: SK.add(ast.literal_eval(l[:l.index(')')+1]))
SH=os.environ.get('SHARD')
if SH:
    _i,_m=map(int,SH.split('/')); P=[p for j,p in enumerate(P) if j%_m==_i]
LOG=os.environ.get('LOG')
done=set()
if LOG and os.path.exists(LOG):
    for l in open(LOG):
        if l.startswith('('): done.add(ast.literal_eval(l[:l.index(')')+1]))
for p in P:
    if p in SK or p in done: continue
    r=run(p); line='%s %s'%(p,r)
    print(line,flush=True)
    if LOG: open(LOG,'a').write(line+'\n')
    if r[0]=='FOUND': print('FOUND!!',flush=True)
print('DONE',flush=True)
