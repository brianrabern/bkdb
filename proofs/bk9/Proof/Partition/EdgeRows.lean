import Partition.WingPermission

/-! # A353 v2 VI §1. Every five through a shared-edge row -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {A K Q : Finset V} {x t : V}

/-- The two common vertices have only one possible exterior neighbour.
It cannot belong to a five through either of them. -/
theorem edge_fives (m : Reverse.Minimum G) (five : G.IsNClique 5 A)
    (six : G.IsNClique 6 K) (two : (A ∩ K).card = 2) (ht : t ∈ A ∩ K)
    (q : G.IsNClique 5 Q) (tq : t ∈ Q) : Q ⊆ K ∨ Q = A := by
  obtain ⟨far,z,_,row,cap⟩ := Tips.edge_wings m five six two
  have inside (u : V) (hu : u ∈ Q) : u ∈ A ∪ K ∨ u = z := by
    by_cases mem : u ∈ A ∪ K
    · exact Or.inl mem
    have hit : u ∈ anchors G (Tips.off A K) t :=
      mem_anchors.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,mem⟩,q.isClique tq hu
        (fun e => mem (e ▸ mem_union_left _ (mem_inter.mp ht).1))⟩
    rw [row _ ht,mem_singleton] at hit
    exact Or.inr hit
  have out : z ∉ Q := by
    intro zq
    have inc : Q.erase z ⊆ anchors G (A ∪ K) z := fun _ hv =>
      mem_anchors.mpr ⟨(inside _ (mem_erase.mp hv).2).resolve_right (mem_erase.mp hv).1,
        q.isClique zq (mem_erase.mp hv).2 (mem_erase.mp hv).1.symm⟩
    have lo : (Q.erase z).card ≤ degIn G (A ∪ K) z := card_le_card inc
    have split : A ∪ K = Tips.wing A K ∪ A ∩ K :=
      (sdiff_union_of_subset (inter_subset_left.trans subset_union_left)).symm
    have dis : Disjoint (Tips.wing A K) (A ∩ K) := sdiff_disjoint
    rw [card_erase_of_mem zq,q.card_eq,split,degIn_union dis] at lo
    have hi : degIn G (A ∩ K) z ≤ (A ∩ K).card := card_le_card (filter_subset _ _)
    omega
  have sub : Q ⊆ A ∪ K := fun _ h =>
    (inside _ h).resolve_right fun e => out (e ▸ h)
  by_cases ok : Q ⊆ K
  · exact Or.inl ok
  obtain ⟨u,uq,uk⟩ := not_subset.mp ok
  have ua := (mem_union.mp (sub uq)).resolve_right uk
  right
  refine eq_of_subset_of_card_le ?_ (by rw [q.card_eq,five.card_eq])
  intro v hv
  by_contra va
  have vk := (mem_union.mp (sub hv)).resolve_left va
  exact far _ (mem_sdiff.mpr ⟨ua,uk⟩) _ (mem_sdiff.mpr ⟨vk,va⟩)
    (q.isClique uq hv (fun e => va (e ▸ ua)))

theorem edge_permissions (m : Reverse.Minimum G) (five : G.IsNClique 5 A)
    (six : G.IsNClique 6 K) (two : (A ∩ K).card = 2) (ht : t ∈ A ∩ K)
    (small : ¬ Large G t) (sub : Q ⊆ K) (q : G.IsNClique 5 Q)
    (hx : x ∈ Q) : Permitted G Q x := by
  have no : ¬ Tips.HasSeven G (A ∪ K) := by
    rintro ⟨U,inc,seven⟩
    have hit : ¬ Disjoint U A := by
      intro dis
      have uk : U ⊆ K := fun _ hv =>
        (mem_union.mp (inc hv)).resolve_left (disjoint_left.mp dis hv)
      have le := card_le_card uk
      rw [seven.card_eq,six.card_eq] at le
      contradiction
    obtain ⟨v,vu,va⟩ := not_disjoint_iff.mp hit
    exact small (Large.five ⟨_,seven,vu⟩ m five va (mem_inter.mp ht).1)
  exact permit_of_three six
    (fun _ => wing_three m five six two.ge (by rw [two]; decide) no) sub q hx

end BK9.V3.Partition
