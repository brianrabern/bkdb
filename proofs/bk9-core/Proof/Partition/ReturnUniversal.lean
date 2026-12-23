import Partition.SplitTips

/-! # A353 v2 VI §4. Returning a universal row when the two tips change sides -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {a b y : V} {F H B P : Finset V}

/-- The three remaining occupants and the tips already use five
incidences of the returning vertex. -/
theorem TipSide.return_degree (s : TipSide G B P a b) (m : Reverse.Minimum G)
    (dis : Disjoint H B) (yp : y ∈ P) : degIn G (H \ {a,b}) y ≤ 4 := by
  have far : Disjoint P ({a,b} : Finset V) :=
    disjoint_right.mpr (by
      intro v hv vp
      rcases mem_insert.mp hv with rfl | e
      · exact s.left.outside vp
      exact s.right.outside (mem_singleton.mp e ▸ vp))
  have bound : ((P.erase y) ∪ {a,b}).card ≤ degIn G (P ∪ {a,b}) y := by
    apply card_le_card
    intro v hv
    rcases mem_union.mp hv with hit | pair
    · obtain ⟨ne,vp⟩ := mem_erase.mp hit
      exact mem_anchors.mpr ⟨mem_union_left _ vp,s.four.isClique yp vp ne.symm⟩
    refine mem_anchors.mpr ⟨mem_union_right _ pair,?_⟩
    rcases mem_insert.mp pair with rfl | e
    · exact (s.left _ yp).symm
    rw [mem_singleton.mp e]
    exact (s.right _ yp).symm
  rw [card_union_of_disjoint (far.mono_left (erase_subset _ _)),card_erase_of_mem yp,
    s.four.card_eq,card_pair s.diff] at bound
  have sep : Disjoint (P ∪ {a,b}) (H \ {a,b}) :=
    disjoint_union_left.mpr ⟨dis.symm.mono s.sub sdiff_subset,disjoint_sdiff⟩
  have cap := (degIn_le_degree (G := G) ((P ∪ {a,b}) ∪ (H \ {a,b})) y).trans (m.degree_le _)
  rw [degIn_union sep] at cap
  omega

/-- Every five through the returning row would lie in the broken eight.
Only three members of the eight remain on this side. -/
theorem Broken.return_free (d : Broken G F a b) (m : Reverse.Minimum G)
    (h : Primary G H B) (s : TipSide G B P a b) (sub : P ⊆ F) (yp : y ∈ P) :
    Free G (insert y (H \ {a,b})) := by
  intro Q qb five
  have yq := five_mem (h.left.mono sdiff_subset) qb five
  have inc := large_five_inside m (d.piece m) (d.large (sub yp)) five yq
    (mem_union_left _ (sub yp))
  have small : Q ⊆ insert y (F \ P) := by
    intro v hv
    rcases mem_insert.mp (qb hv) with rfl | hm
    · exact mem_insert_self _ _
    obtain ⟨vh,out⟩ := mem_sdiff.mp hm
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨(mem_union.mp (inc hv)).resolve_right out,
      fun vp => disjoint_left.mp h.disj vh (s.sub vp)⟩)
  have le := (card_le_card small).trans (card_insert_le _ _)
  rw [five.card_eq,card_sdiff_of_subset sub,d.six,s.four.card_eq] at le
  omega

end BK9.V3.Partition
