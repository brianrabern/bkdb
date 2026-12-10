# Independent Alon-Tarsi check for d1-choosability (all vertices high: list size d(v)-1, so exponent cap d(v)-2).
import sys, networkx as nx
def at_d1(G):
    V=list(G); ix={v:i for i,v in enumerate(V)}; cap=[G.degree(v)-2 for v in V]
    if any(c<0 for c in cap): return False
    polys={tuple([0]*len(V)):1}
    for u,w in G.edges():
        a,b=ix[u],ix[w]; new={}
        for mono,c in polys.items():
            if mono[a]<cap[a]:
                m=list(mono); m[a]+=1; m=tuple(m); new[m]=new.get(m,0)+c
            if mono[b]<cap[b]:
                m=list(mono); m[b]+=1; m=tuple(m); new[m]=new.get(m,0)-c
        polys={m:c for m,c in new.items() if c!=0}
    return len(polys)>0
if __name__=='__main__':
    for line in open(sys.argv[1]):
        p=line.split()
        if p: G=nx.from_graph6_bytes(p[0].encode()); print(p[0], G.number_of_nodes(), G.number_of_edges(), at_d1(G))
