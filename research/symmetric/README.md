# Symmetric counterexample hunt (2026-12-16)

`circ.py DEG NMIN NMAX` enumerates connected circulant graphs C_n(S) of degree DEG up to multiplier equivalence and
tests (DEG−1)-colourability by SAT (CaDiCaL via python-sat, a clique through 0 pre-coloured). Logs: `circ_9.log`, `circ_8.log`.

| Degree | Range | Graphs | Not (DEG−1)-colourable |
| --- | --- | --- | --- |
| 9 | even n, 10 ≤ n ≤ 120 | 289,756 | K10 = C10(1,2,3,4,5) and K9 □ K2 = C18(2,4,6,8,9) only; both have ω ≥ 9 |
| 8 | 9 ≤ n ≤ 80 | 77,097 | K9 and C5[K3] = C15(1,4,5,6) only |

So Borodin–Kostochka holds for every circulant of degree 9 in the range, and the only 8-regular circulants with χ ≥ 8
in the range are K9 and the known 8-mule C5[K3] (which has twins, so no circulant lies in the balanced core of M6).
One implementation; the two expected graphs at each degree are found, which is the only control.
Borodin–Kostochka is proved for vertex-transitive graphs only for Δ ≥ 13 (Cranston–Rabern, "A note on coloring
vertex-transitive graphs", EJC 22(2) P2.1, arXiv 1404.6550); they remark that it likely holds for all Δ ≥ 9 and may be
much easier than the full conjecture. By Rabern's theorem quoted there (Thm 5.2), at Δ = 9 it would follow from
"vertex-transitive, χ = 9 ⇒ K8". That is a natural sub-target. Not done: Cayley graphs of non-cyclic groups, and the
Holt–Royle census of vertex-transitive graphs on ≤ 47 vertices.
