# Referee report 7: the nogood clauses of `hist.py` (2026-12-19)

Target: `research/swap/hist/hist.py` at commit 3b5ff0e, lines 419–814 (clause construction and CEGAR loop).
Brief: find a clause that forbids more than the violation it came from.

**Result: four unsound clause constructions (three distinct errors, one of them in two forms) and one unsound cache key that is
unreachable at the default depth.** Each of the four is shown below with a real graph that is not 8-colourable, a
size-maximum σ-minimum partition of it, and a clause produced by the unmodified code that this true configuration
falsifies. With the four patched, every recorded refutation that I re-ran is still `INFEASIBLE` (list in §8); what I
did not re-run is in §8 too.

Notation: named indices are those of the test model; `U[i,p]` is `U[i,p,t]` at the single moment t = 0;
`nf(i,k,p)` = "k is a neighbour of i and the float k lies in part p"; `pl(o→P | IN, n)` is the cached literal
"o has at most 2 − n neighbours in part P once IN is removed" (line 537).

---

## 1. ERROR A — an absent ghost as a mover into P3 (lines 463, 524–533)

`view_violations` takes IN from `outside`, which contains every used vertex in a 3-part, ghosts included (line 463).
`nogood_lits` gives a float mover p only the literal `FP[p,t][2]` ("it may be hidden instead", line 533). For a
ghost, "not in a 3-part" is `FP[p,t][2]` **or** `¬present[p]`. The clause has no `present` literal, and when p is
absent every literal about p is false (no edges, `U[p,·] = 0`, all `FP[p]` false). So the clause forbids
"p absent, everything else as in the witness", where the exchange has one vertex fewer in IN and is no longer an
enlargement.

Concrete case. G = K12 minus the edges {1,11}, {5,11}, {6,8}, {6,9}, {7,9}, {7,10}, {7,11}, {8,10}. G is not
8-colourable; max |S3| = 4, min σ at that size = 9 (C++ enumeration, checked again with an independent CP-SAT model).
True partition: uncoloured 2; P0 = {0,3,4}, P1 = {1,5,7,11}, P3 = {6,8,9,10}.
Layout: index 0 = vertex 2 (uncoloured), 1 = vertex 8 (float), 2 = vertex 11 (ghost), 3 = a second ghost; the rest unnamed.
* True assignment τ: `F[1]=2` (hidden), `F[2]=1`, ghost 3 absent; edges 0–1, 0–2, 1–2; U as in G.
* Witness w: τ plus ghost 3 present in part 1 with the single edge 1–3.
* Violation found in w: OUT = [], IN = [3] (ghost 3 fits into P3: one hidden P3-neighbour).
* Clause added: `U[3,2] ≥ 1  ∨  nf(3,2,2)  ∨  FP[3][2]`.
* Under τ all three literals are false. The clause says "ghost 3 exists", which is not a fact.

Reach: every enlarging-exchange clause whose IN contains a ghost in a 3-part (base views, tie views, virtual-move
views). `sigma_violations` is not affected (its IN is restricted to fixed designated vertices, line 680).
`k2x.py` always has ghosts (`o1..o3` by default, `x0..x9` with `NAME=e`), and the number of present ghosts there is
determined by the configuration (departed originals, neighbours of the entrants), so there is no "without loss of
generality". In my re-run of I 4, 80 of 2,202 clause constructions had a ghost mover.

## 2. ERROR A′ — an unused pool vertex as a mover into P3 (same lines)

Same omission for pool vertices: no `used[p]` literal. If pool slot p is unused, all its literals are false.

Concrete case. G = K10 minus {1,9}, {2,9}, {4,9}, {5,9}, {7,9}; not 8-colourable, max |S3| = 3, min σ = 7.
True partition: uncoloured 1; P0 = {3,7,8}, P1 = {0,4,6}, P3 = {2,5,9} (vertex 9 is a component of P3 by itself).
Layout: index 0 = vertex 1 (uncoloured), 1 = vertex 9 (fixed in P3), pool 2 = vertex 6 (B = 1), pool 3 = unused in τ.
* Witness w: τ plus pool vertex 3 used, B = 0, edges 0–3 and 1–3.
* Violation: OUT = [], IN = [3]. Clause added: the unit clause `U[3,2] ≥ 1`.
* Under τ (slot 3 unused, `U[3,·] = 0`) it is false. After this clause every solution must use pool slot 3.

This contradicts the file header ("UNSAT is sound for every pool size M: no fact requires a neighbour to be named").
One can argue that a real configuration has a representation in which every pool slot is a real never-moving
3-part neighbour of a designated vertex, and for such representations the clause is valid; but nothing guarantees
that EXTRA such vertices exist (with `NAME=e` the entrants have none by construction), and the argument is nowhere
written. As an implication over model assignments the clause is false. In the re-runs: I 18 had 20 such
constructions, I 4 had 72, the I 8 club sub-case 55.

## 3. ERROR B — two placed vertices that are not adjacent in the witness (lines 477/499/698 against 536–541)

The placement certificate is greedy: o is put into P if it has at most 2 neighbours there after IN has left **and
the earlier placed vertices have arrived** (`add`, lines 477, 499, 698). The clause keeps only the number `nadd`
seen in the witness and the literal `pl(o→P | IN, nadd)`, whose expression `dminus(vw, o, P, IN)` cannot see an
edge between two vertices of OUT: both are in P3 in the view. For two fixed P3 vertices of a base view the edge is
fixed by the model, so nothing is lost. For **two hidden floats** it is a free variable (`nf(o, o2, P, t)` is 0
because o2 is hidden), and for vertices of P3 in a derived view too. If they are not adjacent in the witness
(nadd = 0) the clause also forbids the assignments in which they are adjacent, where the second one has a
neighbour more than certified.

Concrete case. G on vertices 0..11 with edges
0–{1..8}, 1–{2,3,4,5,6,7,8,9}, 2–{3,4,5,6,7,8,9,11}, 3–{4,5,6,7,8,11}, 4–{5,6,7,8}, 5–{6,7,8}, 6–{7,8,10}, 7–{8,11},
9–11, 10–11 (44 edges). Not 8-colourable, max |S3| = 5, min σ = 9.
True partition: uncoloured 0; P0 = {2,3,5}, P1 = {1,6,7}, P3 = {4,8,9,10,11}.
Layout: 0 = vertex 0; 1 = vertex 1 (fixed, part 1); 2 = vertex 5 (fixed, part 0); 3 = vertex 2 (float, in part 0);
4 = vertex 4 (float, hidden); 5 = vertex 11 (float, hidden); 6 = vertex 8 (ghost, present, hidden); vertices 3, 6, 7, 9, 10 unnamed.
* Witness w: τ with the one edge 4–6 (vertices 4–8, both hidden in P3) removed.
* Violation in w (`sigma_violations`): OUT = [4, 6], IN = [1, 2], place = [(4→P0, 0), (6→P0, 0)], then the
  uncoloured vertex has at most 2 neighbours in P1 (`tie = ('col', 1)`).
* Clause (11 literals): `U[1,2] ≥ 2`, `nf(1,3,2)`, `nf(1,5,2)`, `U[2,2] ≥ 1`, `nf(2,3,2)`, `nf(2,5,2)`,
  `¬FP[4][2]`, `¬FP[6][2]`, `¬pl(4→0 | (1,2), 0)`, `¬pl(6→0 | (1,2), 0)`, `¬(d'(0, P1) ≤ 2)`.
* Under τ all eleven are false. In τ vertices 4 and 8 are adjacent, and P0 − 5 + 4 + 8 = {2,3,4,8} is a K4: the
  exchange is not admissible. `E[4,6]` is not in the clause.

Reach: any exchange clause (enlarging, σ, tie, and the same inside a virtual-move recursion) with two hidden floats
in OUT placed in one 3-part; needs floats, kmax ≥ 2. Seen in the re-runs: III 0 (32 constructions), II 9 (52),
II 45 (1), I 4 (102), I 8 club sub-case (131). For the kind "colouring after re-homing OUT" (line 471) I found no
counterexample (several thousand clauses with two hidden floats in OUT) and I believe none exists (a placed vertex
that kills the odd cycle through the uncoloured vertex has at least 3 neighbours in each 3-part), but the code is the
same and the argument is not in the file.

## 4. ERROR C — tie recursion: the edges inside P3 of the tie partition are not fixed (lines 557, 719–721, 510–526)

After a tie, `tie_view` builds the new partition as a view and `view_violations` / `sigma_violations` run on it.
The exactness of these checks rests on "all edges inside the named part of P3 are constants". In a base view that
is enforced (lines 289–292). In the tie view, P3 contains the vertices that entered in the first exchange (IN, and
the old uncoloured vertex), and their edges to P3 are variables. The first-level clause guards only the pairs that
have the **same colour in the first 2-colouring** (line 526); the second-level clause guards only pairs with a
second-level mover. A pair (first-level mover, vertex of P3) that has different colours in the first colouring and
equal colours in the second is unguarded. The σ literal (line 555) does not close the hole: swap one P3-neighbour
of the mover for another and σ is unchanged. The same holds for `nadd` at the second level.

Concrete case. G on vertices 0..11: K11 on 0..10 minus {4,6}, {4,7}, {5,7}, {5,8}, {6,8}, plus the isolated vertex 11.
Not 8-colourable, max |S3| = 5, min σ = 9. True partition: uncoloured 9; P0 = {1,3,10}, P1 = {0,2,4},
P3 = {5,6,7,8,11} (the path 5–6–7–8 and the isolated vertex 11).
Layout: 0 = vertex 9; 1 = vertex 0 and 2 = vertex 4 (fixed, part 1); 3, 4, 5, 6 = vertices 5, 6, 7, 8 (fixed, P3);
7 = vertex 10 (fixed, part 0); 8 = vertex 11 (fixed, P3); 9 = vertex 1 (float, part 0); 10 = vertex 2 (ghost, present,
part 1); 11 = unused pool slot; vertex 3 unnamed.
* τ: index 2 has the P3-neighbours 3 and 6, the two ends of the path 3–4–5–6.
* Witness w: τ with the edge 2–6 replaced by 2–8 (8 is the isolated P3 vertex).
* Violation in w: tie exchange OUT = [4], IN = [2], 4 placed in P1, σ unchanged; then, in the tie partition,
  IN = [4]: vertex 4 goes back into P3, which is now larger (`tie = ('rec', …)`).
* Clause (11 literals): `E[2,5]`, `U[2,2] ≥ 1`, `nf(2,9,2)`, `nf(2,10,2)`, `¬pl(4→1 | (2), 0)`, `¬(Δσ ≤ 0)`,
  `E[2,4]`, `E[4,6]`, `U[4,2] ≥ 1`, `nf(4,9,2)`, `nf(4,10,2)`.
* Under τ all eleven are false. In τ the first exchange is still an admissible tie, but P3 − 4 + 2 + 4 contains the
  5-cycle 2–3–4–5–6: nothing can be enlarged. `E[2,6]` is not in the clause (6 has the other colour in the first
  colouring, where 4 is absent and 5–6 is a separate component).

Reach: every clause of kind `tie = ('rec', …)`, i.e. `HIST_TIEDEPTH ≥ 1` (the default), also when it sits inside a
virtual-move recursion. I 4 had 12 unguarded pairs in my re-run. Virtual-move views alone are not affected: a
virtual move does not change P3.

## 5. GAP D — the cache key of "exactly 3 neighbours" lacks the moment for derived views (line 640)

`key = ('vm3', vw.get('sig', ('base', vw['t'], u)), q)`. For a derived view the key is the part dictionary plus the
uncoloured vertex, without t, while the cached Boolean is `d(vw, u, q) == 3` built from `U[·,·,t]` and `FP[·,t]`.
Two moments whose derived views have the same signature share one Boolean that belongs to the first of them.
This does happen in `k2x.py`: in case I 4 the view of T1 with a uncoloured after the virtual move "a to part 0,
g1 out" has the same signature as the view of T2 with e2 uncoloured after "e2 to part 0, g1 out" (moments 1 and 3,
different variables); 16 such signatures in I 4 (15 when moves into the active part are left out, as `vm_moves`
does), 14 in I 5, 1 each in I 8, III 0, III 15 (`/tmp/ref7/sigcheck.py`, `sigshow.py`). The key is only used with a derived view when `HIST_VM ≥ 2`. At the default
`HIST_VM = 1` it is unreachable. Not demonstrated end to end (my test model has one moment); found by reading, the
collision of keys is computed. Of the recorded runs only `k2x_vm2_II17.log` used depth 2, and that one is a negative
result. The other cache keys (`'pl'`, `'gu'`) contain t and, for `'pl'`, the signature, the uncoloured vertex, IN and
nadd; I found no collision there.

## 6. Notes (no error found)

* **Certificates.** Placement counts all neighbours in the target part (named, floats by their literal, pool, U).
  "New P3 bipartite" = named part 2-coloured exactly + at most one P3-neighbour outside it over all movers; this is
  sufficient because named components are closed (U[a,2,t] = 0, no hidden float adjacent, edges fixed: lines
  289–295, enforced for every base view; `k2x.py` lists every fixed P3 vertex in `comps`/`cyc`, and `state()` asserts it)
  and the hidden floats induce a bipartite graph (cut at line 794). Larger U: guarded by `U ≥ w+1`; smaller U: harmless.
  A float becoming a hidden neighbour of a mover: guarded (line 532). A hidden float in OUT: premise `FP[o][2]` (line 535).
* **σ expression** (lines 543–552): exact symbolic count for every assignment in which the OUT floats are hidden;
  asserted against the witness. Direction is right (`¬(expr ≤ −1)` for a drop, `¬(expr ≤ 0)` for a tie).
* **"At most" instead of "exactly"** in the tie facts (`full`, `adj`: uncoloured has ≤ 3 neighbours; `end`: ≤ 2) is
  sound: the smaller counts are colourings, given the exchange. The virtual-move premise is "exactly 3".
* **`6a` after a virtual move** (line 588): the clause has no premise "at most 4 neighbours in that part", which
  Lemma 6(a) needs. It follows from degree ≤ 9 (a model constraint), exactly 3 neighbours in the new active part and
  at least 2 in P3, so it holds for true configurations of the model; it is not argued in the file.
* **Virtual-move clause** assumes Lemma 4 at the base partition (the leaving vertex has 2 neighbours in its part);
  that is a theorem for true partitions, so the premise "exactly 3 neighbours, vn is one of them, vn in part q" is enough.
* **Catalogue / K6 cut** (line 812): one literal per pair of the set, edge or non-edge, so exactly the induced graph
  is forbidden; no part, float or U is involved; `cat.find_all` tests induced subgraphs of the 3-core. No degree
  literal: d1-AT needs only degree ≤ 9, which the model imposes on every vertex. The catalogue file was not checked.
* **Hidden odd cycle cut** (line 794): valid; `odd_cycle` returns a closed odd walk whose consecutive pairs are edges.
* **`_oldnew`** reads `vw['part'][i]` for IN: correct only because `sigma_violations` restricts IN to fixed
  designated vertices (line 680). Not enforced by an assert.
* **`tie_view` / `vm_view`** copy `comps` and `st` unchanged (stale). Nothing called on a derived view reads them
  except `vm_moves`, which uses `ap` set by `vm_view`. `vm_violations` is never called on a tie view; if it were,
  `ap` would be wrong (only a missed move, not unsound).
* No clause was ever true on its own witness, and no violation was reported on a true configuration (about 19,000
  layouts), so the witness-side functions agree with the existing self-tests.

## 7. Table of clause kinds

| Kind (function) | Implication asserted | Verdict |
| --- | --- | --- |
| colouring, OUT empty (`view_violations` l.469) | no edge from the uncoloured vertex to a same-colour vertex of named P3, its unnamed/hidden P3-neighbours not more than in w ⇒ ⊥ | valid in base and virtual-move views; in tie views see C |
| colouring after re-homing OUT (l.471) | the above without OUT, OUT floats hidden, each o has ≤ 2 − nadd neighbours in its part ⇒ ⊥ | valid for one placed vertex per part; two hidden floats in one part: literal missing (B), no counterexample for this kind |
| enlarging exchange (l.486–505) | no same-colour edge at a mover, unknown P3-neighbours of movers not more, float movers not hidden, OUT floats hidden, placements hold ⇒ ⊥ | **ERROR A, A′** (mover may be absent), **ERROR B** |
| σ-lowering exchange (`sigma_violations`) | admissible as above ∧ Δσ ≤ −1 ⇒ ⊥ | valid except **B** |
| tie, `col` | admissible ⇒ new uncoloured vertex has ≥ 3 / ≥ 2 neighbours in the part | valid except **B** (shown on this kind) |
| tie, `full` / `adj` / `end` / `f6` | admissible ∧ Δσ ≤ 0 ∧ premises of Lemma 4 / F6 in the new partition ⇒ its conclusion | valid except **B** |
| tie, `rec` | admissible ∧ Δσ ≤ 0 ∧ premises of a clause of any kind in the tie view ⇒ ⊥ | **ERROR C**; inherits A, A′, B |
| virtual move + `col`/`full`/`adj`/`end`/`f6`/`6a` (`vm_lits`) | u has exactly 3 neighbours in q, vn one of them in q ∧ premises of the fact after the move ⇒ conclusion | valid (`6a` needs degree ≤ 9, see §6) |
| virtual move + recursion | same premise ∧ premises of the inner clause ⇒ ⊥ | valid if the inner clause is; inherits A, A′, B, C; depth ≥ 2: **GAP D** |
| hidden floats bipartite (l.794) | floats of an odd cycle all hidden ⇒ an edge of it missing | valid |
| K6 / catalogue (l.812) | the induced graph on S is not the forbidden one | valid given the catalogue, ω ≤ 5 and degree ≤ 9 |

## 8. Does it change the recorded results?

I made a copy of `hist.py` with four changes and counters (`/tmp/ref7/fix3/hist.py`; the repository is untouched):

```python
# in nogood_lits, inside "for p in movers:", after line 533
            if p >= self.nd: lits.append(self.used[p].Not())            # A'
            if p in self.present: lits.append(self.present[p].Not())    # A
# after the placement loop (line 541)
        for (o, P, _), (o2, P2, _) in itertools.combinations(v['place'], 2):          # B
            if P == P2 and (o, o2) not in es and (o2, o) not in es: lits.append(self.E[o, o2])
        if 'sig' in vw:                                                               # C
            for a_, b_ in itertools.combinations(sorted(S3), 2):
                if (a_, b_) not in es and (b_, a_) not in es: lits.append(self.E[a_, b_])
# line 640 (D, not applied in my runs, which use HIST_VM = 1):  key = ('vm3', vw['t'], vw.get('sig', ('base', u)), q)
```

Re-runs with this copy, `k2x.build` unchanged, same arguments as the recorded runs (kmax 2, default depths):

| Recorded run | Cases re-run | Result with the fixes | Constructions that needed an added literal |
| --- | --- | --- | --- |
| `k2x_final.log` / `k2x_final2.log`, all cases refuted after cuts (32 and 31; 38 distinct) | I 5, 11, 18, 23, 28, 35; II 7, 9, 10, 16, 21, 24, 29, 33, 34, 41, 44, 45, 50, 52, 56, 63, 66, 67, 68, 71; III 0, 3, 10, 13, 18, 22, 29, 35, 54, 59, 61, 73 | 38 of 38 `INFEASIBLE` | I 18: 20 A′; II 45: 1 B; III 0: 32 B; II 9: 52 B; the others none |
| `k2x_vm_I4.log` | I 4 | `INFEASIBLE`, 20 rounds, 111 s | 80 A, 72 A′, 102 B, 12 C (of 2,202 constructions) |
| `k2x_final3.log` (33 sub-cases) | all 33 | 33 of 33 `INFEASIBLE` | I 8 `{var: i, ids: {w1: 1}, chain: 2}`: 11 A, 55 A′, 131 B; the other 32 use no exchange clause |
| `k2x_vm_II62.log` | II 62 variant i | `INFEASIBLE` | none |
| `k2x_mid.log`, `MID=1` | I 32, II 17, II 62 | 3 of 3 `INFEASIBLE` | none |

Not re-run: II 13 variant i by virtual moves (`k2x_vm_II13.log`, 350 s, above my limit of 5 minutes per run; the
same sub-case is covered by II13C `noc3` and `kc`, which I re-ran and which use no exchange clause); III 15 with
`NAME=e` (round 0, no clause involved); every case refuted at round 0 (no clause involved); `scen.py`, `k2.py` and
the older logs (CAN, CLO, H0, LEFT, …), which use the same clause code with floats or pool vertices and are exposed to A′ and B.
The counts are from one run each; CP-SAT with two workers is not deterministic, so the clause sets of the original
runs were different ones. The fixes themselves are tested (§9), not proved.

## 9. Tests

Scratch code in `/tmp/ref7/` (`truecfg.py`, `enum.cpp`, `harn.py`, `drive.py`, `find_small.py`, `repro.py`,
`krun*.py`, `sigcheck.py`); it is not in the repository and may be gone.

Method. (1) Graphs that are not 8-colourable: a critical core (K9, K6∨C5, K3∨C5∨C5, K4∨C5∨K2, K1∨C5∨C5∨K2,
K4∨C7∨K2, K3∨C5∨C7) plus up to 7 random further vertices, or the complement of a sparse random graph on 9–12
vertices; 9 to 16 vertices. All size-maximum σ-minimum partitions by exhaustive search (C++), every partition used
re-checked in Python; optimum and non-colourability cross-checked against an independent CP-SAT model on 189 graphs
(189 agree). (2) A one-moment `Hist` object with variables only (no theory constraints): the uncoloured vertex,
vertices with fixed parts (whole components of P3 only), floats (3-part or hidden), ghosts (present or absent), pool
vertices (used or not), the rest as counts U. (3) A witness = a true configuration after 1–4 random changes that keep
what the model enforces (edge flips, a float moved, U ± 1, a ghost or pool vertex appearing or vanishing, a pool vertex
changing part). (4) Every clause that `view_violations`, `sigma_violations`, `vm_violations` + `nogood_lits` /
`vm_lits` produce from the witness (unmodified code, called as in `run`) is evaluated, by fixing all variables in
CP-SAT, on the true configuration it came from and on up to 6 other true partitions of the same graph that fit the
same layout. A clause false on a true configuration is a counterexample.

| Code under test | Graphs | Layouts | Witnesses | Clauses | Falsified by a true configuration |
| --- | --- | --- | --- | --- | --- |
| original | 327 | 2,604 | 12,491 | 40,739 | 8,907 by an absent mover (A, A′); 3 B |
| original, `HIST_VM=2`, caches shared across witnesses, edge deletions favoured | 380 | 3,032 | 14,247 | 47,596 | 7,085 A/A′; 15 B; 12 C |
| A, A′ patched | 413 | 3,280 | 15,490 | 51,069 | 143 B; 11 C |
| A, A′, B, C patched (4 runs, two with `HIST_VM=2`, one on graphs of degree ≤ 9) | 1,263 | 10,076 | 47,555 | 190,850 | 0 |

Kinds exercised on the original code (second row): colouring 5,679; enlarging 10,225; σ 2,502; tie `col` 5,485, `adj`
1,214, `full` 523, `f6` 324, `end` 99; tie `rec` 2,165; virtual move with a fact 10,320 (`6a`: 5); virtual move with
recursion 9,060 (of these 1,489 at depth 2). Features: float mover 4,158, ghost mover 4,897, pool mover 5,720, one
hidden float in OUT 4,083, two 2,248, derived view 10,221.

Not exercised: more than one moment (so GAP D is by reading); the model's own constraints (the test model has none;
a counterexample here is a true partition of a real graph, but it need not satisfy degree 8–9 or the scenario
facts); `kind='cyc'` states as such; `HIST_TIEDEPTH > 1`; kmax ≠ 2; the catalogue and K6 cuts and the hidden odd
cycle cut (read only); `6a` after a virtual move (about 20 clauses in all runs together, too few to count as tested);
graphs with more than 16 vertices. The test finds a missing guard only if a true configuration with the right local
structure occurs among my graphs; zero counterexamples after the patch is evidence, not a proof.

## 10. What I read

Line by line: `hist.py` 36–64, 100–200, 226–358 (for the invariants the clauses rely on), 419–814; `xch.py`
(header, `bipartite`, `Nogoods.add`: the same omission A′ is there); `pathclub/cat.py` `find_all`; `twinall.load_cat`;
the four self-tests; `k2x.py` `build` for how parts, floats, ghosts and `comps` are set.
Skimmed: `hist.py` 359–432 (`active_facts`), the rest of `k2x.py`, `k2x_club.py`, `K2X.md` §2, §8, §9.
Not read: `scen.py`, `k2.py`, `twinall.py` apart from the loader, the catalogue data, `docs/archive/LEMMA9_AUDIT.md`.
Taken as given: Lemma 4, Lemma 6(a) (proof in `K2X.md` §9(f) read, looks right), F6, the catalogue, ω ≤ 5.

## 11. Verdict

The clause construction is unsound in four places: a ghost (A) or a pool vertex (A′) taken into P3 is not required
to exist; an edge between two hidden floats taken out of P3 into the same 3-part is not guarded (B); and the
recursion from a tie partition treats the edges of the newly entered vertices inside P3 as constants (C). A and A′
can affect any run whose clauses use ghosts or pool vertices as movers (all `k2x.py` runs with exchange clauses,
and the older scenarios with a pool); B any run with floats and kmax ≥ 2; C any run with tie closure
(`HIST_TIEDEPTH ≥ 1`, the default since 19 December); a fifth defect (D) only runs with `HIST_VM ≥ 2`. Each of A, A′,
B, C is confirmed by a true configuration that the clause forbids, and constructions of all four types occurred in
my re-run of I 4 (A′ or B also in I 18, II 9, II 45, III 0 and one I 8 sub-case); the recorded logs do not say
which clauses the original runs used. With the four
patched, all 38 cut-dependent cases of the main computation, I 4, the 33 sub-cases of `k2x_final3.log`, II 62
variant i and the three `MID=1` cases are still refuted, so I found no recorded result that depends on the
errors; but those results now rest on a patched engine that exists only in `/tmp/ref7`, on single re-runs, and on
a patch that is tested and not proved. For the cases of §8 with a non-zero count the recorded refutation
(unpatched code) should not be cited; cite a re-run with the patch.
