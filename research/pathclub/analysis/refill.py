# Survivor structure over every stored path-club witness (refsat, v2-v6): size of X-x at the final send, how many
# of them have moved, and how many club vertices all of them see.  Run from research/pathclub:  python3 analysis/refill.py
import json, glob, sys, networkx as nx, collections
def comp(G,P,t,v):
    H=G.subgraph([u for u in G if P[u][t]==P[v][t]]); return set(nx.node_connected_component(H,v))
stat=collections.Counter(); ex=[]
for f in sorted(glob.glob('*sat_*.json')):
    if f.startswith('x4'): continue
    d=json.load(open(f)); w=d['wit']; G=nx.Graph(); G.add_nodes_from(w['parts']); G.add_edges_from(w['edges']); P=w['parts']
    x=[r for r in P if r.split('=')[0]=='x'][0]; T=len(P[x]); tf=max(t for t in range(T) if P[x][t]!='3')
    Xf=comp(G,P,tf,x)-{x}; moved=lambda r: len(set(P[r][:tf+1]))>1
    nmoved=sum(moved(r) for r in Xf)
    nb=[u for u in G[x] if P[u][tf]=='3']; club=set().union(*[comp(G,P,tf,u) for u in nb])
    common=set(club)
    for r in Xf: common&=set(G[r])
    maxsee=max(len(set(G[r])&club) for r in Xf)
    stat[(f.split('sat')[0], len(Xf), nmoved, len(common))]+=1
for k,v in sorted(stat.items()): print(k,v)
