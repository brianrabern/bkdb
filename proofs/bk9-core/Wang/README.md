# Lemma 3.4 of Wang's preprint, in Lean

`Lemma34.lean` states Lemma 3.4 of Hongyang Wang, "A proof of the Borodin–Kostochka conjecture"
(arXiv:2612.33470v1), in the preprint's own terms and proves it: `BK9.V3.WangPartition.Lemma34.part1`,
`part2`, `part3`. The dictionary between his notation and the Lean is at the top of that file.

**Why there are sixteen files.** The first Lean proof (`../Proof/Partition`) minimises a potential that
differs from Wang's in one condition: it counts a component that is a tree of four-cliques only if each of
those four-cliques lies in a five-clique of the graph. Wang counts every such component. The other fifteen
files here are copies of fifteen files of `../Proof/Partition` with that condition removed, so that `cost`
is Wang's `e + t`. `make_fork.py` produces them and refuses to run unless the sources have the expected
shape. The differences from the sources are: the namespace (`BK9.V3.WangPartition`), the imports, the
definition of `Tree` (the `node` constructor loses its second argument), and one line of `Charge.lean` that
supplied that argument. No proof in the fifteen files used the condition.

**What is and is not proved.** Proved: the three parts of Lemma 3.4, for the potential `e + t`. Not proved:
his Lemma 3.1 (that the maximum over packings equals `e + t`), which is why `e + t` is taken as the
definition; and nothing else from the preprint. "Red pack" is stated through the property he attaches to it
(the four-clique meets no other four-clique of its side).

To regenerate after a change to the sources: `python3 Wang/make_fork.py .` from `proofs/bk9-core`.
