import RecordGain

/-! # XIII §1. Exactly two contacts outside an H four force a gain of five -/
namespace BK9.V3.Partition.Witness
open Finset SimpleGraph BK9.V3.Slots
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj] {H S B R : Finset V} {u a b c : V}
    (w : Witness G H J S) (mn : Primary G H B)
    (bound : G.degree u ≤ 9) (us : u ∈ S) (sub : R ⊆ H) (four : G.IsNClique 4 R) (ur : u ∈ R)
    (ha : a ∈ anchors J S u) (hb : b ∈ anchors J S u) (ab : a ≠ b)
    (ao : a ∉ R) (bo : b ∉ R)
include w mn bound us sub four ur ha hb ab ao bo

theorem two_beyond_four : GainFive G H u ∧ anchors G H u = insert a (insert b (R.erase u)) := by
  obtain ⟨v,hv,vs⟩ := w.four_second mn bound us sub four ur
  let U := insert a (insert b (R.erase u))
  have inside : U ⊆ H := insert_subset (w.sub (mem_anchors.mp ha).1)
    (insert_subset (w.sub (mem_anchors.mp hb).1) ((erase_subset _ _).trans sub))
  have size : U.card = 5 := by
    unfold U
    rw [card_insert_of_notMem (by simp [ab,ao]),card_insert_of_notMem (by simp [bo]),
      card_erase_of_mem ur,four.card_eq]
  have hit : Completes G U u := by
    intro v h
    rcases mem_insert.mp h with rfl | h
    · exact w.edges (mem_anchors.mp ha).2
    rcases mem_insert.mp h with rfl | h
    · exact w.edges (mem_anchors.mp hb).2
    exact four.isClique ur (mem_of_mem_erase h) (mem_erase.mp h).1.symm
  have gain := w.shared_gain mn bound us inside size hit (by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact .inl (mem_anchors.mp ha).1
    rcases mem_insert.mp hz with rfl | hz
    · exact .inl (mem_anchors.mp hb).1
    by_cases eq : z = v
    · exact .inl (eq.symm ▸ vs)
    exact .inr ⟨v,mem_erase.mpr ⟨(mem_erase.mp hv).1,vs⟩,
      four.isClique (mem_of_mem_erase hz) (mem_of_mem_erase hv) eq⟩)
  exact ⟨gain,(eq_of_subset_of_card_le (show U ⊆ anchors G H u from
    fun _ h => mem_anchors.mpr ⟨inside h,hit _ h⟩)
    ((mn.opposite bound (w.sub us) gain).1.le.trans size.ge)).symm⟩

theorem third_on_four (hc : c ∈ anchors J S u) (ca : c ≠ a) (cb : c ≠ b) : c ∈ R := by
  have mem : c ∈ anchors G H u :=
    mem_anchors.mpr ⟨w.sub (mem_anchors.mp hc).1,w.edges (mem_anchors.mp hc).2⟩
  rw [(w.two_beyond_four mn bound us sub four ur ha hb ab ao bo).2] at mem
  exact mem_of_mem_erase ((mem_insert.mp ((mem_insert.mp mem).resolve_left ca)).resolve_left cb)

end BK9.V3.Partition.Witness
