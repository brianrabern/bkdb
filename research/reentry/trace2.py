import networkx as nx, itertools
from sim import comp, joined, min_partitions
C5K3 = nx.Graph()
for i in range(5):
    for a in range(3):
        for b in range(3):
            if (i, a) < (i, b): C5K3.add_edge((i, a), (i, b))
            C5K3.add_edge((i, a), ((i + 1) % 5, b))
C5K3 = nx.convert_node_labels_to_integers(C5K3)
M72 = C5K3.copy(); M72.remove_nodes_from([0, 6]); M72 = nx.convert_node_labels_to_integers(M72)
r=[2,2,2]; G=M72
done=[False]
def dfs(P,j,v,moved,path):
    if done[0]: return
    A=comp(G,P,j,v); moves=[]
    for u in A:
        if u in moved: continue
        for i in range(3):
            if i==j or sum(1 for w in G[u] if P[w]==i)!=r[i]: continue
            P2=dict(P);P2[u]=i;A2=comp(G,P2,i,u)
            if joined(G,A-{u},A2-{u}): continue
            moves.append((u,i,P2,A2))
    if not moves:
        if A<=moved:
            done[0]=True
            for step in path: print(step)
            print('END active',sorted(A),'part',j)
        return
    for u,i,P2,A2 in moves:
        dfs(P2,i,u,moved|{u},path+[('active',sorted(A),'part',j,'move',u,'->part',i,'new active',sorted(A2))])
for sig,ex,P,j,v in min_partitions(G,r)[:6]:
    dfs(P,j,v,frozenset(),[])
    if done[0]: break
