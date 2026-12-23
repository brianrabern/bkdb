import ThreeTipsBounds

/-! A353 v2 VIII §§3–5. The pointwise external-neighbour test used by
the transport argument is exactly the count used in the static argument. -/

namespace BK9.V3.Partition.WitnessGroups
open Finset Static Inactive

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D U : Finset V} {p q : Position V}
  {T : V → Finset V} {v x : V}

theorem receipt_iff (s : WitnessGroups G J p q D W U T) :
    x ∈ anchors (exterior J (activeGroups G J q.B W U)) (active J W U) v ↔
    x ∈ active J W U ∧ J.Adj v x ∧ ¬ Completes G (anchors G q.B x) v := by
  rw [mem_anchors]
  refine and_congr_right fun hx => ?_
  change J.Adj v x ∧ x ∉ group (activeGroups G J q.B W U) v ↔ _
  rw [same_group,s.group_eq hx,highGroup,mem_completions]

/-- No static notation is needed for the remaining cap. -/
theorem receipt_cap_iff (s : WitnessGroups G J p q D W (typeURows G J q W) T) :
    (∀ v ∈ lowPart J 4 W,
      incoming J W (activeGroups G J q.B W (typeURows G J q W)) (typeURows G J q W) v ≤ 2) ↔
    ∀ v ∈ lowPart J 4 W, ∀ X : Finset V, X.card = 3 →
      (∀ x ∈ X, x ∈ highs J W ∧ ¬ UncountedPair G q x ∧ J.Adj v x ∧
        ¬ Completes G (anchors G q.B x) v) → False := by
  let U := typeURows G J q W
  let P := activeGroups G J q.B W U
  have eq (v x) : x ∈ anchors (exterior J P) (active J W U) v ↔
      x ∈ highs J W ∧ ¬ UncountedPair G q x ∧ J.Adj v x ∧
        ¬ Completes G (anchors G q.B x) v := by
    rw [s.receipt_iff]
    simp only [active,mem_sdiff,mem_typeURows]
    tauto
  constructor
  · intro cap v hv X size all
    have inc : X ⊆ anchors (exterior J P) (active J W U) v :=
      fun x hx => (eq v x).mpr (all _ hx)
    have := (card_le_card inc).trans (cap _ hv)
    omega
  intro no v hv
  by_contra! many
  obtain ⟨X,sub,size⟩ := exists_subset_card_eq
    (show 3 ≤ (anchors (exterior J P) (active J W U) v).card from many)
  exact no v hv X size (fun x hx => (eq v x).mp (sub hx))

end BK9.V3.Partition.WitnessGroups
