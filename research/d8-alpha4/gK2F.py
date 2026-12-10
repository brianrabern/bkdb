# D8*(omega<=6) with alpha(Q)=a, anchored at a maximum independent set S={0..a-1}.
# Split on the attachment pattern: for each nonempty U subset of S, n_U outside vertices have Q-neighbourhood in S exactly U
# (U nonempty since S is maximal), with deg(s) in [7,8]; patterns up to Sym(S).
# Per pattern: CEGAR over the remaining edges; lex symmetry breaking within each class.
# Lazy cuts: independent (a+1)-set, K7, triangle with >=TRI common nbrs, 7-colouring of Q.
import sys,itertools,networkx as nx,time,json,os
from pysat.solvers import Cadical153
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
import subprocess
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); import fastq
LOC=os.environ.get('LOCDIR','/root/bk/local')
FORB8=json.load(open(LOC+'/forb.json'))['forb']; FORB7=json.load(open(LOC+'/forb7.json'))['forb7']
USELOCAL=int(os.environ.get('LOCAL','1'))
LC=fastq.LocalInv(LOC+'/forb_inv.pkl',LOC+'/forb_ds.pkl')
def canon_many(gs):
    p=subprocess.run([LOC+'/labelg','-q'],input='\n'.join(gs)+'\n',capture_output=True,text=True); return p.stdout.split()
N,a=int(sys.argv[1]),int(sys.argv[2]); TRI=int(sys.argv[3]); KC=int(sys.argv[4])
LOG=sys.argv[5] if len(sys.argv)>5 else None
EAGER=int(os.environ.get('EAGER','1'))
subs=[frozenset(c) for r in range(1,a+1) for c in itertools.combinations(range(a),r)]
idx={s:i for i,s in enumerate(subs)}
def patterns():
    out=[]; vec={}
    def dfs(i,rem,deg):
        if i==len(subs):
            if rem==0 and all(7<=d<=8 for d in deg): out.append(tuple(vec[s] for s in subs))
            return
        U=subs[i]; mx=min(rem,min(8-deg[s] for s in U))
        # remaining capacity check
        for k in range(mx+1):
            vec[U]=k; nd=list(deg)
            for s in U: nd[s]+=k
            dfs(i+1,rem-k,nd)
    dfs(0,N-a,[0]*a)
    res=set()
    for v in out:
        forms=[]
        for p in itertools.permutations(range(a)):
            w=[0]*len(subs)
            for s,k in zip(subs,v): w[idx[frozenset(p[x] for x in s)]]=k
            forms.append(tuple(w))
        res.add(min(forms))
    return sorted(res)
from pysat.solvers import Solver as _Solver
class RecSolver:
    def __init__(self):
        self.s=_Solver(name=os.environ.get('SOLVER','cadical153')); self.CL=[]
    def add_clause(self,c):
        if os.environ.get('DUMP'): self.CL.append(list(c))
        return self.s.add_clause(c)
    def solve(self): return self.s.solve()
    def get_model(self): return self.s.get_model()
def colk(Q,fix):
    T=Cadical153(); xv=lambda v,c:KC*v+c+1
    for v in range(N): T.add_clause([xv(v,c) for c in range(KC)])
    for u,v in Q.edges():
        for c in range(KC): T.add_clause([-xv(u,c),-xv(v,c)])
    if fix:
        for s in range(a): T.add_clause([xv(s,0)])
    else: T.add_clause([xv(0,0)])
    r=T.solve(); mm=set(l for l in T.get_model() if l>0) if r else None; T.delete()
    return {v:next(c for c in range(KC) if xv(v,c) in mm) for v in range(N)} if r else None
def run(pat):
    cls={}; i=a
    for U,k in zip(subs,pat):
        for _ in range(k): cls[i]=U; i+=1
    assert i==N
    pool=IDPool(); S=RecSolver(); E={}; TR=pool.id('T'); FA=pool.id('F'); S.add_clause([TR]); S.add_clause([-FA])
    for u,v in itertools.combinations(range(N),2):
        if v<a: E[u,v]=E[v,u]=FA
        elif u<a: E[u,v]=E[v,u]=(TR if u in cls[v] else FA)
        else: E[u,v]=E[v,u]=pool.id((u,v))
    for x in range(a,N):
        L=[E[x,y] for y in range(N) if y!=x]
        for c in CardEnc.atleast(L,7,vpool=pool,encoding=EncType.seqcounter).clauses: S.add_clause(c)
        for c in CardEnc.atmost(L,8,vpool=pool,encoding=EncType.seqcounter).clauses: S.add_clause(c)
    if EAGER:
        for q in itertools.combinations(range(N),a+1):
            lits=[E[x,y] for x,y in itertools.combinations(q,2)]
            if TR in lits: continue
            S.add_clause([l for l in lits if l!=FA])
    def lexleq(A,B,tag):
        prev=None
        for j,(x,y) in enumerate(zip(A,B)):
            S.add_clause([-x,y]+([-prev] if prev else []))
            e=pool.id(('eq',tag,j))
            if prev: S.add_clause([-e,prev])
            S.add_clause([-e,-x,y]); S.add_clause([-e,x,-y])
            base=[-prev] if prev else []
            S.add_clause(base+[x,y,e]); S.add_clause(base+[-x,-y,e]); prev=e
    for i in range(a,N-1):
        if cls[i]==cls[i+1]:
            cols=[c for c in range(N) if c not in (i,i+1)]
            lexleq([E[i,c] for c in cols],[E[i+1,c] for c in cols],i)
    if os.environ.get('KY'):
        import math
        emin=math.ceil((54*N-26)/14)
        AL=[E[u,v] for u,v in itertools.combinations(range(N),2) if E[u,v] not in (TR,FA)]
        fixed=sum(1 for u,v in itertools.combinations(range(N),2) if E[u,v]==TR)
        for c in CardEnc.atleast(AL,emin-fixed,vpool=pool,encoding=EncType.seqcounter).clauses: S.add_clause(c)
    if os.environ.get('IRR'):
        AL=[E[u,v] for u,v in itertools.combinations(range(N),2) if E[u,v] not in (TR,FA)]
        fixed=sum(1 for u,v in itertools.combinations(range(N),2) if E[u,v]==TR)
        for c in CardEnc.atmost(AL,4*N-1-fixed,vpool=pool,encoding=EncType.seqcounter).clauses: S.add_clause(c)
    if os.environ.get('DUMP'):
        from pysat.formula import CNF
        S2=S; 
        # pysat solvers don't export clauses; rebuild by intercepting: use accumulated list
        open(os.environ['DUMP'],'w').write('p cnf %d %d\n'%(pool.top,len(S.CL))+''.join(' '.join(map(str,c))+' 0\n' for c in S.CL)); sys.exit(0)
    it=0; t0=time.time(); CAP=float(os.environ.get('PATCAP','1e9'))
    FR=fastq.Frame(N,E,TR,FA)
    while S.solve():
        if time.time()-t0>CAP: return ('TIMEOUT',it,round(time.time()-t0,1))
        it+=1; M=set(l for l in S.get_model() if l>0)
        adj=FR.build(M)
        if not EAGER:
            I=fastq.find_indep(adj,a+1)
            if I: S.add_clause([E[x,y] for x,y in itertools.combinations(I,2) if E[x,y]!=FA]); continue
        K=fastq.find_clique(adj,7)
        if K: S.add_clause([-E[x,y] for x,y in itertools.combinations(K,2) if E[x,y]!=TR]); continue
        tc=fastq.tri_cut(adj,TRI)
        if tc:
            x,y,z,cn=tc; cut=[-E[x,y],-E[y,z],-E[x,z]]+[-E[t,w] for t in (x,y,z) for w in cn]
            S.add_clause([l for l in cut if l!=-TR]); continue
        if USELOCAL:
            bad=LC.bad(adj)
            for v,Nv in bad:
                lits=[-E[v,u] for u in Nv]
                for p_,q_ in itertools.combinations(Nv,2): lits.append(-E[p_,q_] if (adj[p_]>>q_)&1 else E[p_,q_])
                S.add_clause([l for l in lits if l not in (-TR,FA)])
            if bad: continue
        col=fastq.colour(adj,KC,{s_:0 for s_ in range(a)}) or fastq.colour(adj,KC,{0:0})
        if col is None:
            Q=nx.Graph(); Q.add_nodes_from(range(N)); Q.add_edges_from((u,v) for u in range(N) for v in fastq.bits(adj[u]) if v>u)
            return ('FOUND',it,nx.to_graph6_bytes(Q,header=False).decode().strip())
        S.add_clause([E[u,v] for u,v in itertools.combinations(range(N),2) if col[u]==col[v] and E[u,v]!=FA])
    return ('UNSAT',it,round(time.time()-t0,1))
PC='a4/pat_%d_%d.json'%(N,a)
if os.path.exists(PC): P=[tuple(x) for x in json.load(open(PC))]
else:
    P=patterns(); json.dump(P,open(PC,'w'))
print('patterns',len(P),flush=True)
if os.environ.get('PAT'): P=[tuple(json.loads(os.environ['PAT']))]
done=set()
if LOG and os.path.exists(LOG):
    for l in open(LOG): done.add(tuple(json.loads(l)['p']))
for _f in os.environ.get('DONEFILES','').split(','):
    if _f and os.path.exists(_f):
        for l in open(_f): done.add(tuple(json.loads(l)['p']))
SH=os.environ.get('SHARD')
if SH:
    _i,_m=map(int,SH.split('/')); P=[p for j,p in enumerate(P) if j%_m==_i]
import multiprocessing as mp
def _w(p,q): q.put(run(p))
HCAP=float(os.environ.get('PATCAP','1e9'))
if not os.environ.get('RETRY') and LOG and os.path.exists(LOG+'.timeout'):
    for l in open(LOG+'.timeout'): done.add(tuple(json.loads(l)['p']))
for p in P:
    if p in done: continue
    _t=time.time()
    if os.environ.get('NOFORK'): r=run(p)
    else:
        q=mp.Queue(); pr=mp.Process(target=_w,args=(p,q)); pr.start(); pr.join(HCAP+5)
        if pr.is_alive(): pr.kill(); pr.join(); r=('TIMEOUT',-1,HCAP)
        else: r=q.get()
    print(p,r,'wall %.1f'%(time.time()-_t),flush=True)
    if LOG: open(LOG+('.timeout' if r[0]=='TIMEOUT' else ''),'a').write(json.dumps({'p':list(p),'r':list(r)})+'\n')
print('DONE',flush=True)
