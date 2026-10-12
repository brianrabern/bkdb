"""Graph utilities: graph6 I/O, canonical keys, isomorphism-aware lookup, induced-subgraph search."""
import itertools, shutil, subprocess, collections
import networkx as nx

LABELG = shutil.which('nauty-labelg') or shutil.which('labelg')

def from_g6(s: str) -> nx.Graph:
    return nx.from_graph6_bytes(s.strip().encode())

def to_g6(G: nx.Graph) -> str:
    H = nx.convert_node_labels_to_integers(G, ordering='sorted')
    return nx.to_graph6_bytes(H, header=False).decode().strip()

def degseq(G) -> str:
    return ','.join(map(str, sorted(d for _, d in G.degree())))

def ckey(G: nx.Graph) -> str:
    """Bucket key: a deterministic, library-version-independent isomorphism invariant (n, m, multiset of per-vertex
    (degree, triangles, sorted neighbour degrees)).  Exact identity is always decided by an iso check in the bucket."""
    tri = nx.triangles(G)
    sig = sorted((G.degree(v), tri[v], tuple(sorted(G.degree(u) for u in G[v]))) for v in G)
    import hashlib
    return 'v1:%d:%d:%s' % (G.number_of_nodes(), G.number_of_edges(), hashlib.sha1(repr(sig).encode()).hexdigest()[:20])

def canon_g6_many(g6s):
    """Canonical graph6 for many graphs via nauty labelg, or None if nauty is absent."""
    if not LABELG: return None
    out = subprocess.run([LABELG, '-q'], input='\n'.join(g6s) + '\n', capture_output=True, text=True, check=True).stdout.split()
    return out

class Library:
    """In-memory index of configuration graphs for 'does G contain one of these as an induced subgraph?' queries."""
    def __init__(self, items):            # items: iterable of (config_id, nx.Graph)
        self.idx = collections.defaultdict(list)
        self.sizes = set()
        for cid, H in items:
            self.idx[(H.number_of_nodes(), H.number_of_edges(), degseq(H))].append((cid, H))
            self.sizes.add(H.number_of_nodes())
        self.n = sum(len(v) for v in self.idx.values())

    def find_in(self, G, must_contain=None, max_k=None):
        """Return (config_id, vertex tuple) of an induced copy of a library graph in G, or None.
        must_contain: restrict to subsets containing this vertex (for local searches)."""
        V = list(G); ks = sorted(k for k in self.sizes if k <= len(V) and (max_k is None or k <= max_k))
        for k in ks:
            for S in itertools.combinations(V, k):
                if must_contain is not None and must_contain not in S: continue
                H = G.subgraph(S); m = H.number_of_edges()
                bucket = self.idx.get((k, m, degseq(H)))
                if not bucket: continue
                for cid, Q in bucket:
                    if nx.is_isomorphic(H, Q): return cid, S
        return None
