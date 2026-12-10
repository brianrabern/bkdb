# Route (a): is the forced K2-club re-entry configuration locally reducible?
# Static core (generic case: all named vertices distinct), 14 vertices:
#   K4s  A_p={p,p1,p2,p3}, A_q={q,q1,q2,q3}, A_x={x,x1,x2,x3}
#   P3 history: triangle {p,z1,z2} (t1), then q enters adjacent to p,z2 (t2), then x adjacent to p,q (t3)
#   forced edges: p-z1, p-z2, z1-z2, q-p, q-z2, x-p, x-q
# Global facts used: Delta(G)=9 (local degree <= 9), omega<=5 (no K6),
#   p,q,x have degree 9 with exactly 2 P3-neighbours at their move time:
#     N(p) = {p1,p2,p3,z1,z2} + 4 others  (so q,x are among p's 4 'other-part' neighbours)
#     N(q) = {q1,q2,q3,p,z2} + 4 others; N(x) = {x1,x2,x3,p,q} + 4 others
#   => p not adjacent to any of A_q-q, A_x-x except via its 4 others; encode exact counts below.
# Reducibility: an induced subgraph isomorphic to a minimal d1-AT catalogue graph (6-9 vertices)
#   or one of the 81 alpha<=2 d1-choosable configs => contradiction (G is 9-critical, Delta=9).
# CEGAR: SAT over the free edges; each model checked for K6 and catalogue containment; blocking clause
#   forbids that induced pattern on that vertex subset. UNSAT => configuration impossible (re-entry reducible).
import itertools, subprocess, sys, time, networkx as nx
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

V = ['p','p1','p2','p3','q','q1','q2','q3','x','x1','x2','x3','z1','z2']
ix = {v:i for i,v in enumerate(V)}; N = len(V)
FORCED = set()
def F(a,b): FORCED.add(frozenset((ix[a],ix[b])))
for K in (['p','p1','p2','p3'],['q','q1','q2','q3'],['x','x1','x2','x3']):
    for a,b in itertools.combinations(K,2): F(a,b)
for a,b in [('p','z1'),('p','z2'),('z1','z2'),('q','p'),('q','z2'),('x','p'),('x','q')]: F(a,b)
# exact local neighbourhoods implied by degree 9 + profile (3 own part, 4 other part, 2 in P3):
# p's P3-nbrs at t1 are exactly z1,z2 and its own-part nbrs exactly p1..p3; every other local vertex
# adjacent to p must be one of its 4 other-part nbrs. Only the count is constrained (<=4 such).
EXACT = {'p': ['p1','p2','p3','z1','z2'], 'q': ['q1','q2','q3','p','z2'], 'x': ['x1','x2','x3','p','q']}

CAT = set(l.strip() for l in open('cat_canon.g6')) | set(l.strip() for l in open('a2_canon.g6'))
def canon(gs):
    out = subprocess.run(['/root/bk/local/labelg','-q'], input='\n'.join(gs)+'\n', capture_output=True, text=True).stdout.split()
    return out

pool = IDPool(); S = Cadical153(); E = {}
for a,b in itertools.combinations(range(N),2):
    k = frozenset((a,b))
    E[(a,b)] = E[(b,a)] = ('T' if k in FORCED else pool.id(k))
def lit(a,b): return E[(a,b)]
for a in range(N):
    free = [lit(a,b) for b in range(N) if b!=a and lit(a,b)!='T']
    nf = sum(1 for b in range(N) if b!=a and lit(a,b)=='T')
    cap = 9 - nf
    if a in [ix[v] for v in EXACT]:
        others = [lit(a,b) for b in range(N) if b!=a and V[b] not in EXACT[V[a]] and lit(a,b)!='T']
        forcedothers = sum(1 for b in range(N) if b!=a and V[b] not in EXACT[V[a]] and lit(a,b)=='T')
        cap = 4 - forcedothers
        free = others
    if cap < 0: print('infeasible caps'); sys.exit()
    if free and cap < len(free):
        for c in CardEnc.atmost(free, cap, vpool=pool, encoding=EncType.seqcounter).clauses: S.add_clause(c)

def graph(M):
    G = nx.Graph(); G.add_nodes_from(range(N))
    for a,b in itertools.combinations(range(N),2):
        l = lit(a,b)
        if l=='T' or l in M: G.add_edge(a,b)
    return G
def block_induced(G, sub):
    cl = []
    for a,b in itertools.combinations(sub,2):
        l = lit(a,b)
        if l=='T':
            if not G.has_edge(a,b): pass  # cannot happen
            continue
        cl.append(-l if G.has_edge(a,b) else l)
    return cl

it = 0; t0 = time.time()
while S.solve():
    it += 1
    M = set(l for l in S.get_model() if l > 0); G = graph(M)
    K = max(nx.find_cliques(G), key=len)
    if len(K) >= 6:
        S.add_clause([-lit(a,b) for a,b in itertools.combinations(K[:6],2) if lit(a,b)!='T']); continue
    found = None
    for k in (6,7,8,9):
        subs = [s for s in itertools.combinations(range(N),k) if nx.is_connected(G.subgraph(s))]
        gs = [nx.to_graph6_bytes(nx.convert_node_labels_to_integers(G.subgraph(s)),header=False).decode().strip() for s in subs]
        for s,c in zip(subs, canon(gs)):
            if c in CAT: found = s; break
        if found: break
    if found is None:
        print('SURVIVOR after', it, 'iterations:', nx.to_graph6_bytes(G,header=False).decode().strip())
        print('edges:', sorted((V[a],V[b]) for a,b in G.edges())); sys.exit()
    cl = block_induced(G, found)
    if not cl: print('reducible with forced edges only:', [V[v] for v in found]); sys.exit()
    S.add_clause(cl)
    if it % 50 == 0: print('it', it, '%.0fs' % (time.time()-t0), flush=True)
print('UNSAT: generic re-entry configuration is locally reducible / K6-forcing;', it, 'iterations, %.0fs' % (time.time()-t0))
