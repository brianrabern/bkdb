def alpha(m, X):
    """force z' = c3 to be joined to x's club (case alpha_{z'})"""
    E, Bp, M, L = X['E'], X['Bp'], X['M'], X['L']; x = L
    for k in range(M):
        if k == x or k < L: continue
        for p in (0, 1): m.AddBoolOr([E[x, k].Not(), Bp[k, p].Not(), Bp[x, p].Not(), E[3, k]])
def y4(m, X):
    """force y = c2 to have four neighbours in x's part (cases Y1b / Y2: no twin symmetry)"""
    d0, Bp, L = X['d0'], X['Bp'], X['L']
    for p in (0, 1): m.Add(d0[2, p] == 4).OnlyEnforceIf(Bp[L, p])
