import Partition.BrokenEight

/-! # A353 v2 VI §4. A missing-edge tip cannot have deletion decrease five -/

namespace BK9.V3.Partition
open Finset BK9.F.Parts

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {x y a b : V} {F B H X : Finset V} {p q : Position V}

theorem Primary.large_isolated (h : Primary G H B) (m : Reverse.Minimum G)
    (own : x ∈ H) (large : Large G x) (saves : cost G H = cost G (H.erase x) + 5) :
    anchors G B x ∈ counted G B := by
  have four := (h.opposite (m.degree_le _) own saves).2.1
  refine mem_counted.mpr ⟨filter_subset _ _,.node four
    ⟨_,four.insert (fun _ hv => (mem_anchors.mp hv).2),subset_insert _ _⟩,?_⟩
  intro v hv u ub e
  by_contra out
  have pos : 0 < degIn G (B \ anchors G B x) v :=
    card_pos.mpr ⟨u,mem_anchors.mpr ⟨mem_sdiff.mpr ⟨ub,out⟩,e⟩⟩
  exact (Nat.ne_of_gt pos) (h.large_effect m own large saves hv).zero

theorem Primary.large_inside (h : Primary G H B) (m : Reverse.Minimum G)
    (own : x ∈ H) (large : Large G x) (saves : cost G H = cost G (H.erase x) + 5)
    (piece : Piece G X) (xx : x ∈ X) : anchors G B x ⊆ X := by
  have four := (h.opposite (m.degree_le _) own saves).2.1
  exact (subset_insert x _).trans (large_five_inside m piece large
    (four.insert (fun _ hv => (mem_anchors.mp hv).2)) (mem_insert_self _ _) xx)

theorem Broken.tip_opposite (d : Broken G F a b) (m : Reverse.Minimum G)
    (h : Primary G H B) (fill : Filled H B) (own : a ∈ H)
    (saves : cost G H = cost G (H.erase a) + 5) :
    anchors G B a ⊆ F ∧ b ∈ H := by
  have inc := h.large_inside m own d.tip saves (d.piece m) (by simp)
  have sub : anchors G B a ⊆ F := by
    intro v hv
    have adj := (mem_anchors.mp hv).2
    refine (mem_union.mp (inc hv)).resolve_right ?_
    intro pair
    rcases mem_insert.mp pair with rfl | other
    · exact adj.ne rfl
    exact d.nonedge (mem_singleton.mp other ▸ adj)
  have four := (h.opposite (m.degree_le _) own saves).2.1
  exact ⟨sub,(fill b).resolve_right fun bb => h.right _ (insert_subset bb (filter_subset _ _))
    (four.insert fun _ hv => d.right _ (sub hv))⟩

theorem Broken.split_strict (d : Broken G F a b) (m : Reverse.Minimum G)
    (h : Primary G q.H q.B) (ah : a ∈ q.H) (bh : b ∈ q.H) (yf : y ∈ F) :
    together G (q.largeSwap a y) ⊂ together G q := by
  have by' := (d.right _ yf).ne
  have univ := d.universal m yf
  constructor
  · intro t ht
    obtain ⟨K,x,z⟩ := t
    obtain ⟨size,e,same⟩ := mem_together.mp ht
    refine mem_together.mpr ⟨size,e,?_⟩
    have sub {v w : V} (disp : Tips.Display G K v w) (va : v = a) : w ∈ q.H := by
      have mem := (d.nonedge_in m (show Broken G K v w from ⟨disp,size⟩) (by simp [va])).2
      rcases mem_insert.mp mem with rfl | other
      · exact ah
      exact (mem_singleton.mp other).symm ▸ bh
    by_cases xa : x = a
    · exact .inr ⟨xa.symm ▸ ah,sub e xa⟩
    by_cases za : z = a
    · exact .inr ⟨sub (display_symm e) za,za.symm ▸ ah⟩
    have xy : x ≠ y := fun eq => univ (eq ▸ (show MissingTip G x from ⟨K,z,size,e⟩))
    have zy : z ≠ y := fun eq => univ
      (eq ▸ (show MissingTip G z from ⟨K,x,size,display_symm e⟩))
    simpa [Position.largeSwap,xa,za,xy,zy] using same
  intro sub
  have mem := sub (mem_together.mpr ⟨d.six,d.toDisplay,.inr ⟨ah,bh⟩⟩)
  have same := (mem_together.mp mem).2.2
  simp [Position.largeSwap,d.ne.symm,by',(d.left _ yf).ne,disjoint_left.mp h.disj bh] at same

theorem Broken.tip_not_five (d : Broken G F a b) (m : Reverse.Minimum G)
    (t : Tied G p q) (own : a ∈ q.H) : cost G q.H ≠ cost G (q.H.erase a) + 5 := by
  intro saves
  have h := (t.stable m).primary.flip
  obtain ⟨inc,bh⟩ := d.tip_opposite m h t.filled.flip own saves
  have four := (h.opposite (m.degree_le _) own saves).2.1
  obtain ⟨y,hit⟩ := card_pos.mp (show 0 < (anchors G q.B a).card by rw [four.card_eq]; decide)
  have step := t.toBest.large_exact m own d.tip saves hit
  have e := h.large_effect m own d.tip saves hit
  have le := t.few _ (.single step) t.filled.swap (e.count rfl rfl)
  exact (not_le_of_gt (card_lt_card (d.split_strict m h own bh (inc hit)))) le

end BK9.V3.Partition
