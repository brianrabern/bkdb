# CEGAR: find G on n vertices, Delta<=9 (optionally mindeg>=8), omega<=5, NO independent set meets all K5s,
# and G contains no induced reducible dense config (P7^4 + 81 alpha<=2 configs).
import sys, itertools, time, networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
n=int(sys.argv[1]); mind=int(sys.argv[2]) if len(sys.argv)>2 else 0
F=nx.read_graph6('alpha2_configs.g6')
F=[nx.Graph([(i,j) for i in range(7) for j in range(i+1,7) if j-i<=4])]+F
pool=IDPool(); E={}
for u,v in itertools.combinations(range(n),2): E[u,v]=E[v,u]=pool.id(('e',u,v))
S=Cadical153()
for v in range(n):
    lits=[E[v,u] for u in range(n) if u!=v]
    for c in CardEnc.atmost(lits,bound=9,vpool=pool,encoding=EncType.seqcounter).clauses: S.add_clause(c)
    if mind:
        for c in CardEnc.atleast(lits,bound=mind,vpool=pool,encoding=EncType.seqcounter).clauses: S.add_clause(c)
for T in itertools.combinations(range(n),6): S.add_clause([-E[a,b] for a,b in itertools.combinations(T,2)])
K={}
for T in itertools.combinations(range(n),5):
    k=pool.id(('k',T)); K[T]=k
    for a,b in itertools.combinations(T,2): S.add_clause([-k,E[a,b]])
    S.add_clause([k]+[-E[a,b] for a,b in itertools.combinations(T,2)])
# Chain lemma: three K5s A~B~C sharing K4s with |AuBuC|=7 span P7^4 or P7^4+e (both d1-choosable) -> forbid
for A in K:
    sA=set(A)
    for x in A:
        for b in range(n):
            if b in sA: continue
            B=tuple(sorted(sA-{x}|{b}))
            sB=set(B)
            for y in sB&sA:
                for c in range(n):
                    if c in sA or c in sB: continue
                    C=tuple(sorted(sB-{y}|{c}))
                    if A<C: S.add_clause([-K[A],-K[B],-K[C]])
# eager: no induced copy of any 6-vertex reducible config
for H in F:
    if H.number_of_nodes()!=6: continue
    labs=set()
    for p in itertools.permutations(range(6)):
        labs.add(frozenset(frozenset((p[a],p[b])) for a,b in H.edges()))
    for T in itertools.combinations(range(n),6):
        for L in labs:
            cl=[]
            for a,b in itertools.combinations(range(6),2):
                e=E[T[a],T[b]]
                cl.append(-e if frozenset((a,b)) in L else e)
            S.add_clause(cl)
# eager Overlap-3 Lemma
for A in K:
    sA=set(A)
    for Y in itertools.combinations(A,3):
        pa=sorted(sA-set(Y))
        for bb in itertools.combinations([v for v in range(n) if v not in sA],2):
            B=tuple(sorted(set(Y)|set(bb)))
            if B<A: continue
            for x in pa:
                for y in bb: S.add_clause([-K[A],-K[B],-E[x,y]])
# covering: every vertex lies in a K5 (WLOG for a minimal obstruction core)
if mind==0:
    for v in range(n): S.add_clause([K[T] for T in K if v in T])
# lex symmetry breaking on rows 5..n-1 (Codish et al. sb*): row i >=lex row i+1 over columns != i,i+1
def lex_geq(a,b,tag):
    # a,b lists of literals; encode a >=lex b
    eq_prev=None
    for k,(x,y) in enumerate(zip(a,b)):
        # if all previous equal, then x>=y i.e. not(~x & y)
        S.add_clause(([-eq_prev] if eq_prev else [])+[x,-y])
        e=pool.id(('lexeq',tag,k))
        # e <-> eq_prev & (x<->y)
        pre=[eq_prev] if eq_prev else []
        S.add_clause([-e]+pre if pre else [e,-e]) if False else None
        if eq_prev: S.add_clause([-e,eq_prev])
        S.add_clause([-e,-x,y]); S.add_clause([-e,x,-y])
        S.add_clause(([-eq_prev] if eq_prev else [])+[e,x,y]); S.add_clause(([-eq_prev] if eq_prev else [])+[e,-x,-y])
        eq_prev=e
for i in range(5,n-1):
    cols=[k for k in range(n) if k not in (i,i+1)]
    lex_geq([E[i,k] for k in cols],[E[i+1,k] for k in cols],i)
# symmetry break: vertex 0..4 is a K5
S.add_clause([K[(0,1,2,3,4)]])
def hit(G,K5s):
    T=Cadical153()
    for u,v in G.edges(): T.add_clause([-(u+1),-(v+1)])
    for Q in K5s: T.add_clause([q+1 for q in Q])
    r=T.solve(); m=T.get_model() if r else None; T.delete()
    return {l-1 for l in m if l>0} if r else None
def add_cut(I):
    # either I not independent in G, or some K5 avoids I
    cl=[E[a,b] for a,b in itertools.combinations(sorted(I),2)]
    cl+=[K[T] for T in K if not (set(T)&I)]
    S.add_clause(cl)
HC={}; PV=[0]
t=time.time(); it=0; blocks=0
while S.solve():
    it+=1
    if it%100==0: print('it',it,'pair',PV[0],'blocks',blocks,'%.0fs'%(time.time()-t),flush=True)
    m=set(l for l in S.get_model() if l>0)
    G=nx.Graph(); G.add_nodes_from(range(n)); G.add_edges_from((u,v) for (u,v),x in E.items() if u<v and x in m)
    K5s=[q for q in nx.find_cliques(G) if len(q)==5]
    I=hit(G,K5s)
    if I is not None:
        # extend to maximal independent set for a stronger cut
        for v in range(n):
            if v not in I and not any(G.has_edge(v,w) for w in I): I.add(v)
        add_cut(I); continue
    # Pair lemmas (lazy, short clauses): overlap 3 -> no cross edges; overlap 2 -> <=1 cross edge
    pv=0
    K5set=[tuple(sorted(q)) for q in K5s]
    for A,B in itertools.combinations(K5set,2):
        o=len(set(A)&set(B))
        if o not in (2,3): continue
        cr=[(x,y) for x in set(A)-set(B) for y in set(B)-set(A) if G.has_edge(x,y)]
        if o==3 and cr:
            for x,y in cr: S.add_clause([-K[A],-K[B],-E[x,y]]); pv+=1
        if o==2 and len(cr)>=2:
            for (x,y),(u,w) in itertools.combinations(cr,2): S.add_clause([-K[A],-K[B],-E[x,y],-E[u,w]]); pv+=1
    if pv: PV[0]+=pv; continue
    bad=None
    for H in F:
        gm=GraphMatcher(G,H)
        if gm.subgraph_is_isomorphic(): bad=(H,gm.mapping); break
    if bad is None:
        print('FOUND dense-free R1-obstruction n=%d'%n, nx.to_graph6_bytes(G,header=False).decode().strip(),
              'degs',sorted(d for _,d in G.degree()), 'K5s',len(K5s), flush=True); break
    H,mp=bad; HC[F.index(H)]=HC.get(F.index(H),0)+1
    seen=set()
    for H2 in F:
        if H2.number_of_nodes()==6: continue
        for k,mp2 in enumerate(GraphMatcher(G,H2).subgraph_isomorphisms_iter()):
            Vs=frozenset(mp2)
            if Vs in seen: continue
            seen.add(Vs); Vl=sorted(Vs)
            S.add_clause([(-E[a,b] if G.has_edge(a,b) else E[a,b]) for a,b in itertools.combinations(Vl,2)]); blocks+=1
            if k>2000: break
    if it%200==0: print('it',it,'pairclauses',PV[0],'blocks',blocks,sorted(HC.items(),key=lambda x:-x[1])[:6],'%.0fs'%(time.time()-t),flush=True)
else:
    print('UNSAT: no dense-free R1-obstruction on n=%d mindeg=%d (it %d, blocks %d, %.0fs)'%(n,mind,it,blocks,time.time()-t),flush=True)
