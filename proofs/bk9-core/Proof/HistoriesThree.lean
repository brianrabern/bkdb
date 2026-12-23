import HistoriesCount

/-! VIII §3. Three specified new external contacts force two missing
ones. With two new contacts, a counted partial contact originally on B
suffices for the transfer contradiction at an eligible vertex. -/

namespace BK9.V3.Histories
open Finset Relation BK9.V3.Partition

variable {V : Type} [DecidableEq V] {G M : SimpleGraph V}
  [DecidableRel G.Adj] {D I W N S R : Finset V} {p : Position V}
  {L K : Lift V} {u v y : V}

theorem four_cyclic (four : G.IsNClique 4 R) (sub : R ⊆ S) (hv : v ∈ R) :
    R.erase v ⊆ cyclicRows G S v := by
  intro u hu
  obtain ⟨uv,ur⟩ := mem_erase.mp hu
  obtain ⟨z,hz,ne⟩ := exists_mem_ne (show 1 < (R.erase v).card by
    rw [card_erase_of_mem hv,four.card_eq]; decide) u
  obtain ⟨zv,zr⟩ := mem_erase.mp hz
  exact mem_cyclicRows.mpr ⟨sub hv,mem_anchors.mpr ⟨sub ur,four.isClique hv ur uv.symm⟩,
    z,mem_anchors.mpr ⟨sub zr,four.isClique hv zr zv.symm⟩,ne,
    .single ⟨four.isClique ur zr ne.symm,erase_subset_erase _ sub hz⟩⟩

variable [Fintype V]

theorem three_off (m : Reverse.Minimum G) (j : Joint G p D L K)
    (three : N.card = 3) (contacts : N ⊆ cyclicRows G K.state.H v)
    (four : (cyclicRows G K.state.H v).card = 4)
    (limit : ∀ i R z, K.state.right i = some (R,z) → v ∈ R → (N ∩ R).card ≤ 1) :
    Off K.state.right v := by
  intro i R z lab hv
  have record := (j.stage.tied.stable m).right.label _ _ _ lab
  have sub := four_cyclic record.four record.sub hv
  have dis : Disjoint (R.erase v) (N \ R) := disjoint_sdiff.mono_left (erase_subset _ _)
  have bound := card_le_card (union_subset sub (sdiff_subset.trans contacts : N \ R ⊆ _))
  rw [card_union_of_disjoint dis,card_erase_of_mem hv,record.four.card_eq,four] at bound
  have := limit i R z lab hv
  have := card_sdiff_add_card_inter N R
  omega

theorem three_missing (m : Reverse.Minimum G) (j : Joint G p D L K)
    (w : Witness G (K.state.H \ D) M W) (hv : v ∈ W)
    (three : N.card = 3) (ext : ∀ u ∈ N, External G p D L K v u)
    (limit : ∀ i R z, K.state.right i = some (R,z) → v ∈ R → (N ∩ R).card ≤ 1) :
    v ∈ L.state.H ∧ (cyclicRows G K.state.H v).card = 4 ∧ Off K.state.right v ∧
      ∃ y z, y ≠ z ∧ Missing G p D L K v y ∧ Missing G p D L K v z := by
  have pos : N.Nonempty := card_pos.mp (by omega)
  obtain ⟨old,contacts,_,hi,Y,le,all⟩ := joint_count m j w hv pos ext
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < Y.card by omega)
  have eq := (all _ ha).four m j.stage w hv
  obtain ⟨y,hy,z,hz,ne⟩ := one_lt_card.mp (show 1 < Y.card by omega)
  exact ⟨old,eq,three_off m j three contacts eq limit,y,z,ne,all _ hy,all _ hz⟩

theorem two_missing (m : Reverse.Minimum G) (j : Joint G p D L K)
    (w : Witness G (K.state.H \ D) M W) (hv : v ∈ W)
    (two : 2 ≤ N.card) (ext : ∀ u ∈ N, External G p D L K v u)
    (four : (cyclicRows G K.state.H v).card = 4) :
    ∃ y, Missing G p D L K v y := by
  have pos : N.Nonempty := card_pos.mp (by omega)
  obtain ⟨_,_,_,_,Y,le,all⟩ := joint_count m j w hv pos ext
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < Y.card by omega)
  exact ⟨a,all _ ha⟩

/-- In particular, this applies to the single fixed twin in VIII §4
or to the original B contact in the two-candidate test of XIII. -/
theorem two_counted (m : Reverse.Minimum G) (j : Joint G p D L K)
    (w : Witness G (K.state.H \ D) M W) (hv : v ∈ W)
    (two : 2 ≤ N.card) (ext : ∀ u ∈ N, External G p D L K v u)
    (eligible : Off K.state.right v ∨ 5 ≤ degIn G K.state.H v)
    (old : y ∈ L.state.B) (part : PartialContact G K.state.B v y)
    (count : ∃ C ∈ counted G K.state.B, y ∈ C) : False := by
  classical
  have full := w.enlarge sdiff_subset
  have four := partial_four m (j.stage.tied.stable m).primary.flip full hv part
  obtain ⟨z,miss⟩ := two_missing m j w hv two ext four
  have ne : y ≠ z := fun eq => disjoint_left.mp (j.base.tied.stable m).primary.disj old
    (eq.symm ▸ miss.old)
  exact full.transfer m j.stage.tied hv eligible part (miss.partial m j.stage) ne count

end BK9.V3.Histories
