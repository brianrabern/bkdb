import networkx as nx, itertools
from sim import run
def blowup(sizes):
    G=nx.Graph(); L=[[ (i,a) for a in range(s)] for i,s in enumerate(sizes)]; m=len(sizes)
    for i in range(m):
        G.add_nodes_from(L[i])
        G.add_edges_from(itertools.combinations(L[i],2))
        G.add_edges_from((u,w) for u in L[i] for w in L[(i+1)%m])
    return nx.convert_node_labels_to_integers(G)
from sim import min_partitions
for sizes in [(3,2,2,2,2),(2,3,2,3,2),(3,2,3,2,2)]:
    G=blowup(sizes); D=max(d for _,d in G.degree()); om=max(len(c) for c in nx.find_cliques(G))
    print(sizes,'n',G.number_of_nodes(),'Delta',D,'omega',om)
    if D==6: run(str(sizes),G,[3,2],limit=400000)
