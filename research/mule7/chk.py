import sys,networkx as nx,itertools
from pysat.solvers import Cadical153
def kcol(G,k):
    nodes=list(G); idx={v:i for i,v in enumerate(nodes)}; S=Cadical153(); x=lambda v,c:idx[v]*k+c+1
    for v in nodes: S.add_clause([x(v,c) for c in range(k)])
    for u,v in G.edges():
        for c in range(k): S.add_clause([-x(u,c),-x(v,c)])
    r=S.solve(); S.delete(); return r
def k3e5(G):
    for a,b,c in (t for t in nx.enumerate_all_cliques(G) if len(t)==3):
        if len(set(G[a])&set(G[b])&set(G[c]))>=5: return True
    return False
def vcrit(G): return all(kcol(G.subgraph([u for u in G if u!=v]),6) for v in G)
stats={}
for line in sys.stdin:
    H=nx.from_graph6_bytes(line.strip().encode()); G=nx.complement(H); n=G.number_of_nodes()
    if max(d for _,d in G.degree())>7 or min(d for _,d in G.degree())<6: continue
    if max(len(c) for c in nx.find_cliques(G))>=7: continue
    if kcol(G,6): continue
    a=max(len(c) for c in nx.find_cliques(H))
    k=k3e5(G); vc=vcrit(G)
    stats[(n,a,k,vc)]=stats.get((n,a,k,vc),0)+1
    if not k: print('NO K3vE5:',n,line.strip(),'vcrit',vc,flush=True)
    if vc: print('vertex-critical:',n,'alpha',a,line.strip(),'K3vE5',k,flush=True)
print('summary (n,alpha,hasK3vE5,vcrit):count',stats)
