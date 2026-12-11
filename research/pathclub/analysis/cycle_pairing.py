# Cycle Pairing check: at the final send, do the other three members of X share 4 consecutive club neighbours
# (=> induced K3 v P4)? Run from research/pathclub:  python3 analysis/cycle_pairing.py "v5sat_*.json"
import json, glob, sys, networkx as nx
def comp(G,P,t,v):
    H=G.subgraph([u for u in G if P[u][t]==P[v][t]]); return set(nx.node_connected_component(H,v))
out={}
for f in sorted(glob.glob(sys.argv[1])):
    d=json.load(open(f)); w=d['wit']; G=nx.Graph(); G.add_nodes_from(w['parts']); G.add_edges_from(w['edges']); P=w['parts']
    x=[r for r in P if r.split('=')[0]=='x'][0]; T=len(P[x])
    tf=max(t for t in range(T) if P[x][t]!='3')
    Xf=comp(G,P,tf,x)-{x}
    nb=[u for u in G[x] if P[u][tf]=='3']
    club=set().union(*[comp(G,P,tf,u) for u in nb])
    C=G.subgraph(club)
    # common club-neighbours of all of X-x
    common=set(club)
    for r in Xf: common &= set(G[r])
    # longest induced path inside common
    best=0
    H=C.subgraph(common)
    for comp_ in nx.connected_components(H): best=max(best,len(comp_))
    moved=lambda r: len(set(P[r][:tf+1]))>1
    out[f.split('/')[-1]]=dict(X=sorted(Xf), moved=[moved(r) for r in sorted(Xf)], club=len(club), xsees=sorted(set(G[x])&club),
        perX={r:len(set(G[r])&club) for r in sorted(Xf)}, common=len(common))
for k,v in out.items(): print(k, v['perX'], 'common', v['common'], 'club', v['club'])
