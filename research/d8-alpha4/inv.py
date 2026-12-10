import networkx as nx
def inv_adj(A):
    # A: list of bitmasks on n vertices
    n=len(A); pc=lambda x:bin(x).count('1')
    deg=[pc(a) for a in A]
    vt=[]
    for v in range(n):
        nb=A[v]; e=0; x=nb
        while x:
            b=x&-x; u=b.bit_length()-1; x^=b; e+=pc(A[u]&nb)
        nd=[]; x=nb
        while x:
            b=x&-x; u=b.bit_length()-1; x^=b; nd.append(deg[u])
        # 2-step: multiset over nbrs of (deg, common nbrs)
        cm=[]; x=nb
        while x:
            b=x&-x; u=b.bit_length()-1; x^=b; cm.append((deg[u],pc(A[u]&nb)))
        nn=[]
        for u in range(n):
            if u!=v and not (nb>>u)&1: nn.append((deg[u],pc(A[u]&nb)))
        vt.append((deg[v],e//2,tuple(sorted(cm)),tuple(sorted(nn))))
    return tuple(sorted(vt))
def g6_to_adj(g):
    G=nx.from_graph6_bytes(g.encode()); n=G.number_of_nodes(); A=[0]*n
    for u,v in G.edges(): A[u]|=1<<v; A[v]|=1<<u
    return A
