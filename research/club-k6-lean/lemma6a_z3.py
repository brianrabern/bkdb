"""Machine check (Z3, SMT) of the mathematics in research/club-k6-lean/BK/Lemma6a.lean.  NOT a Lean check: it tests the
statements and the recolouring, not the Lean text.  Each query asserts the hypotheses and the negation of the
conclusion over uninterpreted sorts V (vertices) and C (colours); `unsat` means the statement holds for every
graph and every colour set.  Run: python3 research/club-k6-lean/lemma6a_z3.py"""
from z3 import *
V = DeclareSort('V'); C = DeclareSort('C')
adj = Function('adj', V, V, BoolSort()); P = Function('P', V, BoolSort()); c = Function('c', V, C)
x1, x2, x3, u, y, yp, z, w, a, b = Consts('x1 x2 x3 u y yp z w a b', V); m = Const('m', C)
T = lambda v: Or(v == x1, v == x2, v == x3)
res = {}
# (1) exists_avoid: three distinct colours are not all among two
a1, a2, a3, b1, b2, k = Consts('a1 a2 a3 b1 b2 k', C)
s = Solver(); s.add(Distinct(a1, a2, a3), ForAll([k], Or(k == b1, k == b2))); res['exists_avoid'] = s.check()
# (2) extend_colouring: the recolouring is proper on P + u
swap = lambda v: If(v == m, c(x3), If(v == c(x3), m, v))
cn = lambda v: If(v == u, c(x3), If(T(v), c(v), swap(c(v))))
hyp = [ForAll([z, w], Implies(adj(z, w), adj(w, z))), ForAll([z], Not(adj(z, z))),
       ForAll([z, w], Implies(And(P(z), P(w), adj(z, w)), c(z) != c(w))),
       P(x1), P(x2), P(x3), adj(x1, x2), adj(x1, x3), adj(x2, x3),
       ForAll([z, w], Implies(And(P(z), P(w), T(z), Not(T(w))), Not(adj(z, w)))),
       Not(P(u)), Not(adj(u, x3)),
       ForAll([z], Implies(And(P(z), Not(T(z)), adj(u, z)), Or(z == y, z == yp))),
       m != c(y), m != c(yp)]
s = Solver(); s.add(hyp); s.add(Or(P(a), a == u), Or(P(b), b == u), adj(a, b), cn(a) == cn(b)); res['extend_colouring'] = s.check()
# the hypotheses are consistent (the check above is not vacuous)
s = Solver(); s.add(hyp); res['hypotheses satisfiable'] = s.check()
# without "u not adjacent to x3" the recolouring fails, as it must
s = Solver(); s.add([h for h in hyp if not h.eq(Not(adj(u, x3)))]); s.add(Or(P(a), a == u), Or(P(b), b == u), adj(a, b), cn(a) == cn(b)); res['without u !~ x3'] = s.check()
# (3) assemble: three proper colourings with disjoint colour sets glue to a proper colouring
A, B, D = [Function(n, V, BoolSort()) for n in 'ABD']; K = Datatype('K'); C1 = DeclareSort('C1'); C2 = DeclareSort('C2')
K.declare('k0', ('v0', C)); K.declare('k1', ('v1', C1)); K.declare('k2', ('v2', C2)); K = K.create()
c0 = Function('c0', V, C); c1 = Function('c1', V, C1); c2 = Function('c2', V, C2)
g = lambda v: If(A(v), K.k0(c0(v)), If(B(v), K.k1(c1(v)), K.k2(c2(v))))
s = Solver(); s.add(ForAll([z], Or(A(z), B(z), D(z))))
for S_, f in ((A, c0), (B, c1), (D, c2)): s.add(ForAll([z, w], Implies(And(S_(z), S_(w), adj(z, w)), f(z) != f(w))))
s.add(adj(a, b), g(a) == g(b)); res['assemble'] = s.check()
for k_, v_ in res.items(): print(f'{k_:28s} {v_}')
ok = (res['exists_avoid'] == unsat and res['extend_colouring'] == unsat and res['assemble'] == unsat and res['hypotheses satisfiable'] == sat and res['without u !~ x3'] == sat)
print('ALL AS EXPECTED' if ok else 'UNEXPECTED'); raise SystemExit(0 if ok else 1)
