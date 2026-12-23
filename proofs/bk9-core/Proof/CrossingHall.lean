import CriticalCut
import Mathlib.Combinatorics.Hall.Basic

/-! # Distinct incoming edges in a minimal violation of the crossing bound -/

namespace BK9.V3
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Finset V}

structure CrossingExcess (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : Prop where
  positive : 0 < A.card + B.card
  excess : A.card + 2 * B.card ≤ crossing G A B
  proper : ∀ U ⊆ A, ∀ W ⊆ B, U.card + W.card < A.card + B.card →
    crossing G U W ≤ U.card + 2 * W.card

namespace CrossingExcess

omit [DecidableEq V] in
theorem minimum (pos : 0 < A.card + B.card) (excess : A.card + 2 * B.card ≤ crossing G A B) :
    ∃ U ⊆ A, ∃ W ⊆ B, CrossingExcess G U W := by
  let P (q : Finset V × Finset V) :=
    0 < q.1.card + q.2.card ∧ q.1.card + 2 * q.2.card ≤ crossing G q.1 q.2
  obtain ⟨⟨U,W⟩,hw,best⟩ := exists_min_image ((A.powerset ×ˢ B.powerset).filter P)
    (fun q => q.1.card + q.2.card)
    ⟨(A,B),mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr Subset.rfl,
      mem_powerset.mpr Subset.rfl⟩,pos,excess⟩⟩
  obtain ⟨hu,hw'⟩ := mem_product.mp (mem_filter.mp hw).1
  have ua := mem_powerset.mp hu
  have wb := mem_powerset.mp hw'
  refine ⟨U,ua,W,wb,(mem_filter.mp hw).2.1,(mem_filter.mp hw).2.2,?_⟩
  intro X hx Y hy smaller
  by_contra! fail
  have pos : 0 < X.card + Y.card := by
    by_contra! zero
    have : Y = ∅ := card_eq_zero.mp (by omega)
    simp [this,crossing] at fail
  exact smaller.not_ge (best (X,Y) (mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_powerset.mpr (hx.trans ua),mem_powerset.mpr (hy.trans wb)⟩,pos,fail.le⟩))

/-- Each vertex of A asks once, each vertex of B twice. -/
def requests (A B : Finset V) : Finset (V × Bool) :=
  (A ×ˢ {false}) ∪ (B ×ˢ {false,true})

def options (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (i : V × Bool) :=
  (cutEdges G A B).filter (fun e => i.1 = e.1 ∨ i.1 = e.2)

theorem hall (m : CrossingExcess G A B) (U : Finset (V × Bool)) (sub : U ⊆ requests A B) :
    U.card ≤ (U.biUnion (options G A B)).card := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
  · simp
  let W := U.image Prod.fst
  have incl : U ⊆ requests (A ∩ W) (B ∩ W) := by
    intro j hj
    have w : j.1 ∈ W := mem_image_of_mem _ hj
    rcases mem_union.mp (sub hj) with l | r
    · obtain ⟨a,t⟩ := mem_product.mp l
      exact mem_union_left _ (mem_product.mpr ⟨mem_inter.mpr ⟨a,w⟩,t⟩)
    · obtain ⟨b,t⟩ := mem_product.mp r
      exact mem_union_right _ (mem_product.mpr ⟨mem_inter.mpr ⟨b,w⟩,t⟩)
  have upper := (card_le_card incl).trans (card_union_le _ _)
  rw [card_product, card_product, card_singleton, card_pair (by decide : false ≠ true)] at upper
  have enough : (A \ W).card + (B \ W).card < A.card + B.card := by
    have := card_sdiff_add_card_inter A W
    have := card_sdiff_add_card_inter B W
    have := card_pos.mpr (show U.Nonempty from ⟨_,hi⟩)
    omega
  have smaller := m.proper _ sdiff_subset _ sdiff_subset enough
  have cover : cutEdges G A B ⊆ U.biUnion (options G A B) ∪ cutEdges G (A \ W) (B \ W) := by
    intro e he
    obtain ⟨a,b,g⟩ := mem_cutEdges.mp he
    by_cases l : e.1 ∈ W
    · obtain ⟨j,hj,eq⟩ := mem_image.mp l
      exact mem_union_left _ (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨he,.inl eq⟩⟩)
    by_cases r : e.2 ∈ W
    · obtain ⟨j,hj,eq⟩ := mem_image.mp r
      exact mem_union_left _ (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨he,.inr eq⟩⟩)
    exact mem_union_right _ (mem_cutEdges.mpr ⟨mem_sdiff.mpr ⟨a,l⟩,mem_sdiff.mpr ⟨b,r⟩,g⟩)
  have count := (card_le_card cover).trans (card_union_le _ _)
  rw [card_cutEdges,card_cutEdges] at count
  have := card_sdiff_add_card_inter A W
  have := card_sdiff_add_card_inter B W
  have := m.excess
  omega

theorem select (m : CrossingExcess G A B) :
    ∃ f : V × Bool → V × V, Set.InjOn f ↑(requests A B) ∧
      ∀ i ∈ requests A B, f i ∈ options G A B i := by
  let J := requests A B
  let opt (i : {j // j ∈ J}) := options G A B i.val
  obtain ⟨f,inj,mem⟩ := (all_card_le_biUnion_card_iff_exists_injective opt).mp (by
    intro T
    let P := Function.Embedding.subtype (fun j => j ∈ J)
    have inc : T.map P ⊆ J := by
      intro j hj
      obtain ⟨i,_,rfl⟩ := mem_map.mp hj
      exact i.property
    have le := m.hall _ inc
    rw [card_map] at le
    apply le.trans
    apply card_le_card
    intro e he
    obtain ⟨j,hj,g⟩ := mem_biUnion.mp he
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
    exact mem_biUnion.mpr ⟨i,hi,g⟩)
  refine ⟨fun i => if hi : i ∈ J then f ⟨i,hi⟩ else (i.1,i.1), ?_, ?_⟩
  · intro i hi j hj eq
    simp only [J,mem_coe.mp hi, mem_coe.mp hj, dite_true] at eq
    exact congrArg Subtype.val (inj eq)
  · intro i hi
    simp only [J,hi,dite_true]
    exact mem _

end CrossingExcess
end BK9.V3
