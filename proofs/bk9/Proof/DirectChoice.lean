import DirectStars
import NoSecondFive

/-! # XIV §1. Choosing a repeat that avoids a retained star and a reservation. -/
namespace BK9.V3.Direct.Frame
open Finset Reverse MuleLists MuleLemmas Tips
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A : Finset V} {q y d v : V} (f : Frame G A q y)

theorem misses (m : Minimum G) (left : ∀ a ∈ A, ∃ b ∈ f.B, ¬ G.Adj a b)
    (diff : f.E q ≠ f.E f.w) (hd : d ∈ f.E q) : ∃ v ∈ f.B, ¬ G.Adj d v := by
  by_cases three : f.T.card = 3
  · obtain ⟨six,i,no⟩ := f.three_centre left three
    have out : d ∈ off (f.T ∪ f.B) (f.T ∪ A) := by
      have k := (f.ext _ f.tip _ hd).2
      simp only [mem_insert,mem_union,not_or] at k
      simp [off,k.2.1,k.2.2.1,k.2.2.2]
    have eq := ((triangle_wings m f.five six (by rw [i,three]) no).2.1 q
      (by rw [i]; exact f.tip)).2 d (mem_anchors.mpr ⟨out,(f.ext _ f.tip _ hd).1⟩)
    obtain ⟨_,_,v,hv,_⟩ := f.basic
    refine ⟨v,hv,fun e => ?_⟩
    have a : v ∈ anchors G ((f.T ∪ f.B) ∪ (f.T ∪ A)) d :=
      mem_anchors.mpr ⟨mem_union_left _ (mem_union_right _ hv),e⟩
    rw [eq,mem_singleton] at a
    exact disjoint_left.mp f.apart f.tip (mem_union_right _ (a ▸ hv))
  have n : f.T.card = 2 := by have := f.centre.size; have := f.upper; omega
  have pair : f.T = {q,f.w} := (eq_of_subset_of_card_le
    (insert_subset f.tip (singleton_subset_iff.mpr f.other)) (by rw [card_pair f.ne,n])).symm
  by_contra! full
  have qo := disjoint_left.mp f.apart f.tip
  have wo := disjoint_left.mp f.apart f.other
  have dn : d ∉ f.T ∪ (A ∪ f.B) := fun h =>
    (f.ext _ f.tip _ hd).2 (mem_insert_of_mem h)
  have six : G.IsNClique 5 (insert q (insert f.w A)) := by
    have a := f.triangle.insert (a := f.w) (fun _ h => f.centre.full _ f.other _ (mem_union_left _ h))
    exact a.insert (by
      intro u h
      rcases mem_insert.mp h with rfl|k
      · exact f.five.isClique (mem_union_left _ f.tip) (mem_union_left _ f.other) f.ne
      exact f.centre.full _ f.tip _ (mem_union_left _ k))
  have ww : f.w ∉ insert q f.B := by
    simp [f.ne.symm,show f.w ∉ f.B from fun h => wo (mem_union_right _ h)]
  have sub : insert q f.B ⊆ f.T ∪ f.B := insert_subset (mem_union_left _ f.tip) subset_union_right
  have four : G.IsNClique 4 (insert q f.B) := by
    have c := f.five.card_eq
    rw [card_union_of_disjoint (f.apart.mono_right subset_union_right),n] at c
    exact ⟨fun _ i _ j => f.five.isClique (sub i) (sub j),by
      rw [card_insert_of_notMem (fun h => qo (mem_union_right _ h))]; omega⟩
  have wd : ¬ G.Adj f.w d := by
    intro h
    have k := f.centre.cover _ f.other d h (fun r => dn (mem_union_left _ r))
    exact disjoint_left.mp (f.exterior m diff).1 hd
      (k.resolve_left (fun r => dn (mem_union_right _ r)))
  exact no_second_five m four (show f.w ≠ d from fun e => dn (mem_union_left _ (e ▸ f.other))) wd
    (fun _ k => f.five.isClique (mem_union_left _ f.other) (sub k) (fun e => ww (e.symm ▸ k)))
    (by intro x i; rcases mem_insert.mp i with rfl|k; exact (f.ext _ f.tip _ hd).1.symm; exact full _ k)
    (mem_insert_self ..) (disjoint_union_right.mpr
      ⟨disjoint_insert_right.mpr ⟨fun k => qo (mem_union_left _ k),f.separate⟩,
      disjoint_insert_right.mpr ⟨fun k => wo (mem_union_left _ k),
        disjoint_singleton_right.mpr (fun k => dn (mem_union_right _ (mem_union_left _ k)))⟩⟩) six

end BK9.V3.Direct.Frame
