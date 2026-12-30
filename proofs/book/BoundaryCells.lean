import BoundaryForest
import BoundaryPack

/-! # Minimising the number of live pieces

A two-vertex switch carries at most two live pieces. A threefold
overlap can therefore survive only between two singleton switches. -/
namespace ThreeEdges.Boundary
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static ThreeEdges.Bits
open scoped Classical
variable {V T : Type} [Fintype V] [DecidableEq V] [Fintype T]
  {G : SimpleGraph V} [DecidableRel G.Adj] {H : Finset V}
  {D : T → Finset V}

def visits (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V)
    (D : T → Finset V) (x : V) := univ.filter fun t => x ∈ ports G H (D t)

noncomputable def waste (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V)
    (D : T → Finset V) (x : V) :=
  (visits G H D x).filter fun t => ¬Once G H (D t) x

noncomputable def active (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V)
    (D : T → Finset V) (c : V → Colour) := univ.filter fun t => Live G H (D t) c

omit [Fintype V] in
theorem visits_iff {x : V} {t : T} : t ∈ visits G H D x ↔ x ∈ ports G H (D t) := by
  simp [visits]

variable (fr : Frame G H) (piece : ∀ t, Piece G H (D t))
    (one : ∀ x ∈ H, (visits G H D x).card + (waste G H D x).card ≤ 3)
    (cap : ∀ x ∈ H, (visits G H D x).card ≤ 3)
    {c : V → Colour} (proper : Good G H c)
    (best : ∀ d, Good G H d → (active G H D c).card ≤ (active G H D d).card)

omit [Fintype V] in
include fr piece one proper best in
theorem few {x : V} (i : x ∈ H) (big : 1 < (cell G H c x).card) :
    (active G H D c ∩ visits G H D x).card ≤ 1 := by
  obtain ⟨d,hd,diff,same⟩ := turn fr proper i big
  let A := active G H D c
  let B := visits G H D x
  have sub : active G H D d ⊆ (A \ B) ∪ (B \ A) ∪ waste G H D x := by
    intro t h
    have p := (mem_filter.mp h).2
    by_cases n : x ∈ ports G H (D t)
    · by_cases v : Once G H (D t) x
      · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨visits_iff.mpr n,fun a =>
          change (piece t) v diff same (mem_filter.mp a).2 p⟩))
      exact mem_union_right _ (mem_filter.mpr ⟨visits_iff.mpr n,v⟩)
    exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr
      ⟨mem_univ _,missed same n p⟩,fun a => n (visits_iff.mp a)⟩))
  have l : A.card ≤ (A \ B).card + (B \ A).card + (waste G H D x).card :=
    (best d hd).trans ((card_le_card sub).trans ((card_union_le ..).trans
      (Nat.add_le_add_right (card_union_le ..) _)))
  have hi : B.card + (waste G H D x).card ≤ 3 := one x i
  have a := card_sdiff_add_card_inter A B
  have b := card_sdiff_add_card_inter B A
  rw [inter_comm] at b
  change (A ∩ B).card ≤ 1
  omega

def cells (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V)
    (c : V → Colour) (U : Finset V) := (ports G H U).image (cell G H c)

omit [Fintype V] [Fintype T] in
theorem distinct {U : Finset V} (c : V → Colour) :
    Set.InjOn (cell G H c) ↑(single G H U) := by
  intro x i y j e
  have m := self_cell (G := G) (c := c) (mem_filter.mp (single_sub i)).1
  rw [e] at m
  exact (mem_filter.mp m).2.1.resolve_right (fun a => (mem_filter.mp i).2.2 y (single_sub j) a)

noncomputable def loadAt (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V)
    (D : T → Finset V) (c : V → Colour) (Q : Finset V) :=
  (active G H D c).filter fun t => Q ∈ cells G H c (D t)

omit [Fintype V] in
include fr piece one proper best in
theorem thin (Q : Finset V) :
    (loadAt G H D c Q).card ≤ 2 ∨ ∃ x ∈ H, Q = {x} ∧ loadAt G H D c Q ⊆ visits G H D x := by
  classical
  let A := active G H D c
  let B := H.filter fun x => cell G H c x = Q
  have sub : loadAt G H D c Q ⊆ B.biUnion (fun x => A ∩ visits G H D x) := by
    intro t h
    obtain ⟨i,u⟩ := mem_filter.mp h
    obtain ⟨x,m,k⟩ := mem_image.mp u
    exact mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨(mem_filter.mp m).1,k⟩,
      mem_inter.mpr ⟨i,visits_iff.mpr m⟩⟩
  rcases B.eq_empty_or_nonempty with z|⟨x,m⟩
  · left; have k := card_le_card sub; simp [z] at k; simp [k]
  have ⟨i,e⟩ := mem_filter.mp m
  have inc : B ⊆ Q := by
    intro v h
    have ⟨a,b⟩ := mem_filter.mp h
    rw [← b]
    exact self_cell a
  by_cases big : 1 < Q.card
  · left
    have k := card_le_card sub
    refine (k.trans card_biUnion_le).trans ?_
    have price (y) (h : y ∈ B) : (A ∩ visits G H D y).card ≤ 1 :=
      few fr piece one proper best (mem_filter.mp h).1
        (by rw [(mem_filter.mp h).2];exact big)
    have l := sum_le_sum price
    rw [sum_const,smul_eq_mul,mul_one] at l
    exact l.trans ((card_le_card inc).trans (e ▸ short fr proper i))
  have eq := eq_of_subset_of_card_le (singleton_subset_iff.mpr (inc m))
    (by rw [card_singleton];omega)
  right
  refine ⟨x,i,eq.symm,fun t h => ?_⟩
  obtain ⟨y,my,k⟩ := mem_biUnion.mp (sub h)
  have d : y = x := mem_singleton.mp (eq.symm ▸ inc my)
  exact d ▸ (mem_inter.mp k).2

end ThreeEdges.Boundary
