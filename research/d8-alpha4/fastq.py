# Fast inner-loop helpers (bitset graphs) for the CEGAR searches; replaces networkx in the hot loop.
import subprocess, itertools
from pysat.solvers import Cadical153

def bits(x):
    while x:
        b=x&-x; yield b.bit_length()-1; x^=b

class Frame:
    def __init__(s,N,E,TR,FA):
        s.N=N; s.fixed=[]; s.var=[]
        for u in range(N):
            for v in range(u+1,N):
                l=E[u,v]
                if l==TR: s.fixed.append((u,v))
                elif l!=FA: s.var.append((u,v,l))
    def build(s,M):
        adj=[0]*s.N
        for u,v in s.fixed: adj[u]|=1<<v; adj[v]|=1<<u
        for u,v,l in s.var:
            if l in M: adj[u]|=1<<v; adj[v]|=1<<u
        return adj

def find_clique(adj,k):
    N=len(adj)
    def rec(R,P,r):
        if r==0: return R
        while P:
            if bin(P).count('1')<r: return None
            v=(P&-P).bit_length()-1; P&=~(1<<v)
            out=rec(R+[v],P&adj[v],r-1)
            if out: return out
        return None
    return rec([],(1<<N)-1,k)

def find_indep(adj,k):
    N=len(adj); full=(1<<N)-1
    return find_clique([full&~a&~(1<<i) for i,a in enumerate(adj)],k)

def tri_cut(adj,T):
    for x in range(len(adj)):
        for y in bits(adj[x]>>(x+1)<<(x+1)):
            for z in bits(adj[x]&adj[y]>>(y+1)<<(y+1)):
                cn=adj[x]&adj[y]&adj[z]
                if bin(cn).count('1')>=T: return x,y,z,list(bits(cn))[:T]
    return None

def g6_local(adj,v):
    nb=list(bits(adj[v])); n=len(nb); out=[]
    for j in range(1,n):
        aj=adj[nb[j]]
        for i in range(j): out.append((aj>>nb[i])&1)
    while len(out)%6: out.append(0)
    return chr(n+63)+''.join(chr(63+int(''.join(map(str,out[i:i+6])),2)) for i in range(0,len(out),6)), nb

import pickle
import os,sys; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); from inv import inv_adj
class LocalInv:
    def __init__(s,path=None,dspath=None):
        L_=os.environ.get('LOCDIR',os.path.join(os.path.dirname(os.path.abspath(__file__)),'local')); path=path or L_+'/forb_inv.pkl'; dspath=dspath or L_+'/forb_ds.pkl'
        s.T=pickle.load(open(path,'rb')); s.cache={}; D=pickle.load(open(dspath,'rb')); s.OK=D['ok']; s.AMB=D['amb']
    def bad(s,adj):
        res=[]
        for v in range(len(adj)):
            d=bin(adj[v]).count('1')
            if d not in (7,8): continue
            nb=list(bits(adj[v])); pos={u:i for i,u in enumerate(nb)}
            A=[0]*d
            for i,u in enumerate(nb):
                x=adj[u]&adj[v]
                for w in bits(x): A[i]|=1<<pos[w]
            ds=(d,tuple(sorted(bin(a).count('1') for a in A)))
            if ds in s.OK: continue
            if ds in s.AMB:
                key=(d,tuple(A)); f=s.cache.get(key)
                if f is None:
                    f=(d,inv_adj(A)) in s.T; s.cache[key]=f
            else: f=True
            if f: res.append((v,nb))
        return res
class LocalCheck:
    def __init__(s,labelg,F8,F7): s.L=labelg; s.F={8:F8,7:F7}; s.cache={}
    def bad(s,adj):
        """vertices v (deg 7/8) whose neighbourhood type is d1-forbidden: list of (v,nb)"""
        todo=[];res=[]
        for v in range(len(adj)):
            d=bin(adj[v]).count('1')
            if d not in (7,8): continue
            g,nb=g6_local(adj,v); key=(d,g)
            if key in s.cache:
                if s.cache[key]: res.append((v,nb))
            else: todo.append((v,nb,key))
        if todo:
            p=subprocess.run([s.L,'-q'],input='\n'.join(k[1] for _,_,k in todo)+'\n',capture_output=True,text=True)
            for (v,nb,key),c in zip(todo,p.stdout.split()):
                f=bool(s.F[key[0]].get(c,False)); s.cache[key]=f
                if f: res.append((v,nb))
        return res

def colour(adj,K,pre=None):
    """K-colouring as list, or None. pre: dict v->colour (if infeasible, ignored by caller)."""
    N=len(adj); T=Cadical153(); xv=lambda v,c:K*v+c+1
    for v in range(N): T.add_clause([xv(v,c) for c in range(K)])
    for u in range(N):
        for v in bits(adj[u]>>(u+1)<<(u+1)):
            for c in range(K): T.add_clause([-xv(u,c),-xv(v,c)])
    for v,c in (pre or {}).items(): T.add_clause([xv(v,c)])
    r=T.solve()
    if not r: T.delete(); return None
    m=T.get_model(); T.delete()
    return [next(c for c in range(K) if m[xv(v,c)-1]>0) for v in range(N)]

from pysat.card import CardEnc as _CE, EncType as _ET
from pysat.formula import IDPool as _IP
def colour_bal(adj,K,pre,sub,cap):
    """K-colouring with each colour class having <= cap vertices in `sub`; None if impossible."""
    N=len(adj); T=Cadical153(); xv=lambda v,c:K*v+c+1; pool=_IP(start_from=K*N+1)
    for v in range(N): T.add_clause([xv(v,c) for c in range(K)])
    for u in range(N):
        for v in bits(adj[u]>>(u+1)<<(u+1)):
            for c in range(K): T.add_clause([-xv(u,c),-xv(v,c)])
    for v,c in (pre or {}).items(): T.add_clause([xv(v,c)])
    for c in range(K):
        for cl in _CE.atmost([xv(v,c) for v in sub],cap,vpool=pool,encoding=_ET.seqcounter).clauses: T.add_clause(cl)
    r=T.solve()
    if not r: T.delete(); return None
    m=T.get_model(); T.delete()
    return [next(c for c in range(K) if m[xv(v,c)-1]>0) for v in range(N)]
def colour_min(adj,K,pre,sub):
    import math
    c0=colour(adj,K,pre)
    if c0 is None: return None
    cap=math.ceil(len(sub)/K)
    while True:
        c=colour_bal(adj,K,pre,sub,cap)
        if c is not None: return c
        cap+=1
