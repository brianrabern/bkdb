import K6Free.Colouring

/-!
# The K₆-free chain: what is proved and what is still assumed

The target is v3 note A-021: a graph with `Δ ≤ 9` and no `K₆` is 8-colourable.

`k6free_colorable` derives that statement from two hypotheses, each an exact part of the notes
that is **not yet formalised**:

* `MatchingTheorem G`: note A-020 for ordinary graphs (which rests on A-019 and A-014 §4).
* `ReferenceState G`: note A-021 §§2–4 (witnesses, clique supports, the reference state).

Everything else, namely A-021 §1, is proved in `K6Free.States`.  No `sorry`, no added axiom.
-/

open Finset

namespace BK9.K6Free

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

open Classical in
/-- The vertices `v` of `J` with `J - v` `k`-colourable. -/
noncomputable def removable (G : SimpleGraph V) (J : Finset V) (k : ℕ) : Finset V :=
  J.filter fun v => ColOn G (J.erase v) k

open Classical in
/-- The *highs* of `J`: removable for five colours, with six neighbours in `J`. -/
noncomputable def highs (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V) : Finset V :=
  (removable G J 5).filter fun v => degIn G J v = 6


variable [Fintype V] {U A R : Finset V} {h : V}


end BK9.K6Free
