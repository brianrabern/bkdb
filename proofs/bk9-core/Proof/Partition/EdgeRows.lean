import Partition.WingPermission

/-! # A353 v2 VI §1. Every five through a shared-edge row -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {A K Q : Finset V} {x t : V}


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
