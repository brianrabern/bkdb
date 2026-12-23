/-
THE SKELETON.  The main line of the proof of K6 at Δ = 9, top down.

Core Lean 4 only.  **This file contains `sorry`.**  It is not in `check.sh`; run `sh research/club-k6-lean/skeleton.sh`,
which compiles it and lists the lemmas that are still `sorry`.  The theorem `k6_at_nine` at the end
is proved from them; when the list is empty the theorem is proved.  In words: `research/club-k6-lean/PROOF.md`.

The proof in one paragraph.  Take a critical counterexample.  Split its vertices but one into two
3-colourable parts and a bipartite part, optimally (the bipartite part as large as possible, then
as few edges inside parts as possible); put the vertex left out in a part where it just fails to
fit.  A *walk* is a sequence of such optimal partitions in which, at each step, one vertex of the
component of the left-out vertex takes its place and moves to another part, by fixed rules, each
vertex at most once.  Four lemmas: a walk of length 0 exists (`partition`); every partition of a
walk has the local structure of Lemma 4 (`structure_lemma`); a vertex of the active component that
has not moved can move, and the result is again a walk (`shuffle`); the active component always has
such a vertex (`supply`).  So there are walks of every length.  But each vertex moves at most
once (`too_long`).

    k6_at_nine
    ├── critical           a counterexample gives a critical one                       PROVED
    ├── walks              walks of every length                                       proved from:
    │   ├── partition      an optimal partition exists: a walk of length 0             PROVED
    │   └── step           a walk can be made one move longer                          proved from:
    │       ├── structure_lemma   Lemma 4 for every partition of a walk                sorry
    │       ├── supply     the active component has a vertex that has not moved        proved from:
    │       │   ├── no_exhaust_three   the active component is a K4 of a 3-part        sorry
    │       │   ├── no_exhaust_edge    it is a triangle of the bipartite part          sorry
    │       │   └── no_exhaust_path    it is a longer odd cycle                        sorry
    │       └── shuffle    a walk and one more legal move give a longer walk           PROVED from:
    │           ├── Walk.extend   bookkeeping                                          PROVED
    │           └── move_exists   the rules name a move; optimality is kept            PROVED
    └── too_long           a walk is no longer than the number of vertices             PROVED

Two kinds of object.  A `Walk` is bare: where each vertex is at each time, which vertex moves,
that every partition is optimal, and that the rules are followed.  Nothing about K4s, cycles or
degrees is part of it.  A `Hist` (`History.lean`) is the decorated sequence that the exhaustion
lemmas work in: it carries Lemma 4 as fields.  `structure_lemma` is the only bridge from the first
to the second, so Lemma 4 is proved once and `partition` and `shuffle` do not carry it.

The rules speak about one step (`StepOK`): the parts, the left-out vertex, the vertices that may
still move, the vertex that moves and where it goes.  They are the rule set of
`docs/archive/LEMMA9_AUDIT.md` §5 and `research/swap/hist/CANONICAL.md` §14: S3F; the order of targets in
the bipartite part (an entry that does not exhaust before one that does; a K2 component before a
long path); canonical exit; rule C′.  These statements have not been tested against a formal
proof of the lemmas that use them.
-/
import BK.Walk
import BK.Move

namespace BK

open Classical

/-! ### The lemmas of the main line -/

/-- **Partition.**  A critical counterexample has an optimal (3,3,2) partition with one vertex left
out, and that vertex can be put in a 3-part where it has at most three neighbours: a walk of
length 0.  (Finiteness, `exists_isMin`; the count 3 + 3 + 2 ≤ 9, `start_fits`.)  PROVED. -/
theorem partition {n : Nat} {G : Graph n} (hG : CritCounter G) : ∃ W : Walk G.adj, W.N = 0 := by
  have hedge : ∃ v w, G.adj v w := by
    apply Classical.byContradiction
    intro h
    apply hG.ncol
    exact ⟨fun _ => ⟨0, by decide⟩, fun x y hxy => absurd ⟨x, y, hxy⟩ h⟩
  obtain ⟨v, w, hvw⟩ := hedge
  obtain ⟨c, hc⟩ := hG.crit v ⟨w, hvw⟩
  obtain ⟨p, hmin⟩ := exists_isMin (enumFin n) ((enumFin n).prod (enumFin n))
    (partOfColouring G v c (fun x y hxy hx hy => hc x y ⟨hxy, hx, hy⟩))
  rcases start_fits hG.deg hG.ncol p with ⟨z1, z2, z3, hz⟩ | ⟨z1, z2, z3, hz⟩
  · refine walk0 p hmin 0 (by decide) ⟨z1, z2, z3, ?_⟩
    intro z hl ha
    have hne : z ≠ p.u := by
      intro e
      rw [e] at ha
      exact G.irrefl _ ha
    exact hz z ((locOf_eq0 p 0 z hne).mp hl) ha
  · refine walk0 p hmin 1 (by decide) ⟨z1, z2, z3, ?_⟩
    intro z hl ha
    have hne : z ≠ p.u := by
      intro e
      rw [e] at ha
      exact G.irrefl _ ha
    exact hz z ((locOf_eq1 p 1 z hne).mp hl) ha

/-- **Structure (Lemma 4).**  In every partition of a walk the active component is a K4 of a 3-part
or an odd cycle of the bipartite part and a whole component; every vertex of it can be left out;
an active vertex has at most four neighbours in another 3-part; an unmoved vertex of a K4 that
sends into the bipartite part has two neighbours there.  In Lean: the walk has a `Hist`. -/
theorem structure_lemma {n : Nat} {G : Graph n} (hG : CritCounter G) (W : Walk G.adj) :
    ∃ H : Hist G.adj, Agrees W H := by
  sorry

/-- **A move exists.**  If the active component has a vertex that has not moved, the rules name
a vertex `y` and a part `q`: `y` is in the active component and has not moved, the partition with
`y` left out is again optimal (exchanges along the component), `y` just fails to fit in `q`
(degree 9), and the step follows the rules.  PROVED (`Move.lean`). -/
theorem move_exists {n : Nat} {G : Graph n} (hG : CritCounter G) (R : Run G.adj) (x : Fin n)
    (hx : R.H.act R.H.N x) (hf : Fresh R.H R.H.N x) :
    ∃ (y : Fin n) (q : Fin 3), R.W.toSeq.act R.W.N y ∧ R.W.toSeq.Fresh R.W.N y ∧
      q ≠ R.W.loc R.W.N y ∧
      OptimalFor G.adj (nextLoc (R.W.loc R.W.N) y q) y ∧
      FitsFor G.adj (nextLoc (R.W.loc R.W.N) y q) y ∧
      StepOK G.adj (R.W.loc R.W.N) (R.W.toSeq.des R.W.N) (R.W.toSeq.Fresh R.W.N) y q :=
  R.move_exists G.symm G.irrefl hG.deg x hx hf

/-- **Shuffle.**  If the active component has a vertex that has not moved, there is a walk one
move longer.  From `move_exists` and `Walk.extend`. -/
theorem shuffle {n : Nat} {G : Graph n} (hG : CritCounter G) (R : Run G.adj) (x : Fin n)
    (hx : R.H.act R.H.N x) (hf : Fresh R.H R.H.N x) : ∃ W' : Walk G.adj, W'.N = R.W.N + 1 := by
  obtain ⟨y, q, hact, hfresh, hq, hopt, hfit, hrule⟩ := move_exists hG R x hx hf
  exact R.W.extend y q hact hfresh hq hopt hfit hrule

/-- **No exhaustion, K4 of a 3-part** (Cranston–Rabern Lemma 9; Proposition L9). -/
theorem no_exhaust_three {n : Nat} {G : Graph n} (hG : CritCounter G) (R : Run G.adj) (x : Fin n)
    (hx : R.H.act R.H.N x) (hl : R.H.loc R.H.N x ≠ 2) : ¬ Exhausted R.H := by
  sorry

/-- **No exhaustion, triangle of the bipartite part** (the K2 lemma).  The witness case is
`Hist.witness_K6'`; the frame for the other cases is `Hist.sender_idle_or_once`. -/
theorem no_exhaust_edge {n : Nat} {G : Graph n} (hG : CritCounter G) (R : Run G.adj)
    (x a b c : Fin n) (hx : R.H.act R.H.N x) (hl : R.H.loc R.H.N x = 2)
    (htri : ∀ w, R.H.act R.H.N w → w = a ∨ w = b ∨ w = c) : ¬ Exhausted R.H := by
  sorry

/-- **No exhaustion, longer odd cycle of the bipartite part** (Theorem T′). -/
theorem no_exhaust_path {n : Nat} {G : Graph n} (hG : CritCounter G) (R : Run G.adj) (x : Fin n)
    (hx : R.H.act R.H.N x) (hl : R.H.loc R.H.N x = 2)
    (hlong : ¬ ∃ a b c, ∀ w, R.H.act R.H.N w → w = a ∨ w = b ∨ w = c) : ¬ Exhausted R.H := by
  sorry

/-! ### The main line, proved from the lemmas above -/

/-- **Supply.**  The active component of a run always has a vertex that has not moved. -/
theorem supply {n : Nat} {G : Graph n} (hG : CritCounter G) (R : Run G.adj) :
    ∃ x, R.H.act R.H.N x ∧ Fresh R.H R.H.N x := by
  apply Classical.byContradiction
  intro hno
  have hex : Exhausted R.H := fun x hx hf => hno ⟨x, hx, hf⟩
  obtain ⟨ar, har, _⟩ := R.H.arrival R.H.N (Nat.le_refl _)
  by_cases hl : R.H.loc R.H.N ar = 2
  · by_cases ht : ∃ a b c, ∀ w, R.H.act R.H.N w → w = a ∨ w = b ∨ w = c
    · obtain ⟨a, b, c, h⟩ := ht
      exact no_exhaust_edge hG R ar a b c har hl h hex
    · exact no_exhaust_path hG R ar har hl ht hex
  · exact no_exhaust_three hG R ar har hl hex

/-- **Step.**  A walk can be made one move longer. -/
theorem step {n : Nat} {G : Graph n} (hG : CritCounter G) (W : Walk G.adj) :
    ∃ W' : Walk G.adj, W'.N = W.N + 1 := by
  obtain ⟨H, hWH⟩ := structure_lemma hG W
  obtain ⟨x, hx, hf⟩ := supply hG ⟨W, H, hWH⟩
  exact shuffle hG ⟨W, H, hWH⟩ x hx hf

/-- **Walks of every length.** -/
theorem walks {n : Nat} {G : Graph n} (hG : CritCounter G) : ∀ N, ∃ W : Walk G.adj, W.N = N := by
  intro N
  induction N with
  | zero => exact partition hG
  | succ k ih =>
    obtain ⟨W, hW⟩ := ih
    obtain ⟨W', hW'⟩ := step hG W
    exact ⟨W', by rw [hW', hW]⟩

/-- **K6 at Δ = 9.**  A graph with maximum degree at most 9 that is not 8-colourable contains a
K6.  Proved from the `sorry` lemmas above. -/
theorem k6_at_nine : K6Statement := by
  intro n G hd hc
  apply Classical.byContradiction
  intro hk
  obtain ⟨G', hG'⟩ := critical (G := G) ⟨hd, hc, hk⟩
  obtain ⟨W, hW⟩ := walks hG' (n + 1)
  have h := too_long W.toSeq
  omega

end BK
