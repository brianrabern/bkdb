"""Checks for What does a boundary force?  Python 3 plus NetworkX.
Tests examples and the determinant calculation. Not a formal proof.
"""
from itertools import combinations, permutations
from random import Random
import networkx as nx


def build(m=4, layers=3, crossed=False):
    """m triples in each layer. Vertex numbers are contiguous, highs first."""
    assert m >= 4 and m % 2 == 0
    assert layers % 3 == 0
    n = 3*m*layers
    g = nx.Graph()
    for z in range(0,n,9*m):
        for j in range(3*m):
            nx.add_cycle(g,[z+j,z+j+3*m,z+j+6*m])
    rows = []
    pieces = []
    for i in range(layers):
        b = n+i*(7*m//2)
        def s(j,k):
            return 3*m*i+3*(j%m)+k
        for j in range(m):
            a = b+2*j
            g.add_edge(a,a+1)
            for k in range(3):
                g.add_edge(s(-1 if crossed and j == 0 and k == 2 else j,k),a)
                g.add_edge(s(j+1,k),a+1)
            pieces.append([a,a+1])
        for j in range(m//2):
            a = b+2*m+3*j
            nx.add_cycle(g,[a,a+1,a+2])
            for k in range(3):
                for u in [j,j+m//2]:
                    g.add_edge(s(0 if crossed and u == m-1 and k == 2 else u,k),a+k)
            pieces.append([a,a+1,a+2])
    for comp in pieces:
        rows.append(sum(1<<w for v in comp[:2] for w in g[v] if w<n))
        ports = [w for v in comp for w in g[v] if w<n]
        assert len(ports)==len(set(ports))==6
    assert all(g.degree(v)==4+int(v<n) for v in g)
    return g,n,pieces,rows


def rank2(rows):
    pivots={}
    for x in rows:
        while x:
            k=x.bit_length()
            if k not in pivots:
                pivots[k]=x
                break
            x ^= pivots[k]
    return len(pivots)


def connectivity(g,n):
    """A connected graph of order >= 5 survives every deletion of <=3
    vertices if it survives every triple deletion. A low has degree 4.
    """
    full=(1<<len(g))-1
    nb=[sum(1<<v for v in g[w]) for w in range(len(g))]
    for a,b,c in combinations(range(len(g)),3):
        keep=full ^ (1<<a) ^ (1<<b) ^ (1<<c)
        todo=seen=keep & -keep
        while todo:
            v=todo & -todo
            todo ^= v
            add=nb[v.bit_length()-1] & keep & ~seen
            todo |= add
            seen |= add
        assert seen==keep
    d=nx.DiGraph()
    N=len(g)
    for v in g:
        d.add_edge(v,v+N,capacity=1 if v>=n else 99)
    for x,y in g.edges:
        d.add_edge(x+N,y,capacity=1)
        d.add_edge(y+N,x,capacity=1)
    assert min(nx.minimum_cut_value(d,i,j+N) for i,j in combinations(range(n),2))==5


def failures(g,n,pieces,cols):
    assert all(cols[u]!=cols[v] for u,v in g.edges if u<n and v<n)
    return {i for i,C in enumerate(pieces) if not any(
        all(col!=cols[w] for v,col in zip(C,cs) for w in g[v] if w<n)
        for cs in permutations(range(4),len(C)))}


def examples():
    g,n,pcs,rows=build()
    assert len(g)==78 and n==36
    connectivity(g,n)
    constant=[j//12 for j in range(n)]
    assert not failures(g,n,pcs,constant)
    for i in range(3):
        for j in range(6):
            if j<4:
                choices=[(0,1,2),(1,0,2),(2,1,0)]
                cols=[choices[k if u in (j,(j+1)%4) else 0][(layer-i)%3]
                      for layer in range(3) for u in range(4) for k in range(3)]
            else:
                cols=[int(u==j-4) if layer==i else 1+(layer-i)%3
                      for layer in range(3) for u in range(4) for k in range(3)]
            assert failures(g,n,pcs,cols)=={6*i+j}
    print("78 vertices, 4-connected, mixed high cut 5, all 18 private failures verified")
    for m in range(4,32,2):
        for crossed in (False,True):
            g,n,pcs,rows=build(m,crossed=crossed)
            assert rank2(rows)==len(rows)-(0 if crossed else 3)
    print("Rank verified with and without the switch through 30 triples per layer")


def parity(perm):
    return (-1)**sum(x>y for i,x in enumerate(perm) for y in perm[i+1:])


def det(a,p):
    return sum(parity(perm)*prod(a[i][j] for i,j in enumerate(perm))
               for perm in permutations(range(len(a))))%p


def prod(seq):
    v=1
    for x in seq:
        v*=x
    return v


def determinant_checks():
    # Compare the signed sum directly to the two-box expansion.
    rng=Random(29)
    for q,p in [(3,3),(4,2),(5,5)]:
        r=q-1
        n=2*r
        perms=[(v,parity(v)) for v in permutations(range(q))]
        for _ in range(12):
            a=[[rng.randrange(p) for _ in range(n)] for _ in range(n)]
            z=[[rng.randrange(p) for _ in range(r)]+[0] for _ in range(n)]
            c=[rng.randrange(p) for _ in range(n)]
            def values(v,j):
                return [sum(a[i][j*r+s]*z[i][v[s]] for s in range(r))
                        for i in range(n)]
            u=[(values(v,0),e) for v,e in perms]
            w=[(values(v,1),e) for v,e in perms]
            lhs=sum(e*f*prod(x[i]+y[i]-c[i] for i in range(n))
                    for x,e in u for y,f in w)%p
            rhs=0
            for I in combinations(range(n),r):
                J=sorted(set(range(n))-set(I))
                rhs+=prod(det([a[i][j*r:(j+1)*r] for i in S],p)
                          *det([z[i][:r] for i in S],p) for j,S in enumerate((I,J)))
            assert lhs==rhs%p
        print("Signed expansion checked at q =",q)


def pair_checks():
    """All dimension <= 2 subspaces in the two-box test, marked slot 0."""
    # Quotient by 1111. Representatives are the bitmasks 0 through 7.
    def align(x,pi):
        a=sum(1<<pi[i] for i in range(3) if x & (1<<i))
        return min(a,a^15)
    permutations4=list(permutations(range(4)))
    bad={x:{pi for pi in permutations4 if align(x>>3,pi)==(x&7)}
         for x in range(1,64)}
    spaces={frozenset(),*(frozenset([x]) for x in bad)}
    spaces.update(frozenset([x,y,x^y]) for x,y in combinations(bad,2))
    for W in spaces:
        allowed=set(permutations4).difference(*(bad[x] for x in W))
        assert any(pi[0]!=0 for pi in allowed)
        if 9 not in W:
            assert any(pi[0]==0 for pi in allowed)
    print(len(spaces),"two-box subspaces verified")


if __name__=="__main__":
    pair_checks()
    examples()
    determinant_checks()
