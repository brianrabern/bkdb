import Partition.ExtraDesignation

/-! # A353 v2 VIII §5. Convert designations into options at double occupancy -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {p q : Position V} {i x y v : V} {R T : Finset V}

/-- T consists of the two H candidates. Along with two B options these
supply four distinct members of F. The second H candidate maintains
coverage, so every designation now on B can be released. -/
theorem Ordinary.five_options (a : Ordinary G q i x R) (m : Reverse.Minimum G)
    (c : Chosen G p q) (two : T.card = 2) (out : Disjoint q.B T)
    (mem : T ⊆ actual G p i) (opt : T ⊆ options G p q)
    (many : 2 ≤ (R ∩ options G p q).card)
    (allow : G.IsNClique 6 (actual G p i) → ∀ y ∈ R, Permitted G (insert x R) y) :
    5 ≤ ((R ∪ T) ∩ options G p q).card := by
  have b := c.toBest
  obtain ⟨_,active,sub⟩ := a.reference m b
  have recd := a.record (b.stable m).toGood
  have dis := out.mono_left recd.sub
  have size : (R ∪ T).card = 6 := by rw [card_union_of_disjoint dis,recd.four.card_eq,two]
  have eq := eq_of_subset_of_card_le (union_subset sub mem)
    (size.symm ▸ b.first.terminal.actual_bound m b.first.toReady i :
      (actual G p i).card ≤ (R ∪ T).card)
  have six : G.IsNClique 6 (actual G p i) :=
    ⟨b.first.terminal.actual_clique m b.first.toReady i,by rw [← eq,size]⟩
  have free : T ⊆ freeRows G p i :=
    fun _ h => (mem_options.mp (opt h)).free m c (mem h) six.card_eq
  have keep : R ∩ options G p q ⊆ freeRows G p i := fun _ h =>
    (mem_options.mp (mem_inter.mp h).2).free m c (sub (mem_inter.mp h).1) six.card_eq
  have selected : Selected G p i := by
    have le := card_le_card (union_subset keep free)
    rw [card_union_of_disjoint (dis.mono_left inter_subset_left),two] at le
    exact ⟨active,by omega⟩
  have covered := a.covered_before m b selected
  rw [b.left] at covered
  obtain ⟨v,hv,ne⟩ := exists_mem_ne (show 1 < T.card by omega) x
  have outside : v ∉ insert x q.B := fun h =>
    disjoint_right.mp out hv ((mem_insert.mp h).resolve_left ne)
  apply (b.first.toStable.five_designations m covered).trans
  apply card_le_card
  intro y hy
  obtain ⟨ya,yd⟩ := mem_inter.mp hy
  have yrt : y ∈ R ∪ T := eq.symm ▸ ya
  refine mem_inter.mpr ⟨yrt,?_⟩
  rcases mem_union.mp yrt with yr|yt
  · exact mem_options.mpr (a.option_of_release m c yr yd
      (a.keep_extra m b (free hv) outside y) (allow six y yr))
  exact opt yt

end BK9.V3.Partition
