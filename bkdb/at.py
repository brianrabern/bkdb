"""Alon-Tarsi certificates.  find_witness() searches; check_witness() verifies a stored witness by an independent
computation (single-coefficient DP over edges), so a stored certificate can be re-checked without trusting the finder."""
import functools

def caps_for(G, rule='d-1', lists=None):
    V = sorted(G)
    if rule == 'd-1': return {v: G.degree(v) - 2 for v in V}          # list size d-1 => exponent cap d-2
    if rule == 'custom': return {v: lists[str(v)] - 1 for v in V}
    raise ValueError(rule)

def find_witness(G, caps):
    """Return an exponent vector t (dict v->t_v, t_v<=caps[v], sum t = |E|) whose coefficient in prod_{uv}(x_u-x_v)
    is nonzero, or None.  Truncated polynomial expansion."""
    V = sorted(G); ix = {v: i for i, v in enumerate(V)}; cap = [caps[v] for v in V]
    if any(c < 0 for c in cap): return None
    polys = {tuple([0] * len(V)): 1}
    for u, w in sorted(tuple(sorted(e)) for e in G.edges()):
        a, b = ix[u], ix[w]; new = {}
        for mono, c in polys.items():
            if mono[a] < cap[a]:
                m = list(mono); m[a] += 1; m = tuple(m); new[m] = new.get(m, 0) + c
            if mono[b] < cap[b]:
                m = list(mono); m[b] += 1; m = tuple(m); new[m] = new.get(m, 0) - c
        polys = {m: c for m, c in new.items() if c != 0}
        if not polys: return None
    mono, c = next(iter(sorted(polys.items())))
    return {V[i]: mono[i] for i in range(len(V))}

def coefficient(G, t):
    """Independent check: coefficient of prod x_v^{t_v} in prod_{u<v, uv in E}(x_u - x_v), by memoised recursion over
    edges processed in a *different* order (reverse) with remaining-exponent state."""
    V = sorted(G); ix = {v: i for i, v in enumerate(V)}
    E = sorted((tuple(sorted(e)) for e in G.edges()), reverse=True)
    @functools.lru_cache(maxsize=None)
    def f(k, rem):
        if k == len(E): return 1 if not any(rem) else 0
        u, w = E[k]; a, b = ix[u], ix[w]; s = 0
        if rem[a] > 0:
            r = list(rem); r[a] -= 1; s += f(k + 1, tuple(r))
        if rem[b] > 0:
            r = list(rem); r[b] -= 1; s -= f(k + 1, tuple(r))
        return s
    return f(0, tuple(t[v] for v in V))

def check_witness(G, caps, t):
    if sorted(t) != sorted(G): return False, 'vertex set mismatch'
    if any(t[v] < 0 or t[v] > caps[v] for v in G): return False, 'exponent exceeds cap'
    if sum(t.values()) != G.number_of_edges(): return False, 'degree sum != |E|'
    c = coefficient(G, t)
    return (c != 0), 'coefficient=%d' % c
