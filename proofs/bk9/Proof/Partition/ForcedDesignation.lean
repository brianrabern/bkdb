import Partition.CoverRelease

/-! # A353 v2 VI §2. Ordinary holes have a forced designation and a unique side -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {i j x y t : V} {p q : Position V} {Q R T : Finset V}

theorem Stable.assigned_index (g : Stable G p) (m : Reverse.Minimum G)
    (mem : x ∈ actual G p i) (d : x ∈ assigned G p) : Designates G p i x := by
  obtain ⟨j,h⟩ := mem_assigned.mp d
  have eq : i = j := by
    by_contra diff
    exact disjoint_left.mp (g.terminal.actual_apart m g.toReady diff) mem h.2.1
  exact eq.symm ▸ h

theorem Exception.permission (e : Exception G p i t) (m : Reverse.Minimum G) (g : Stable G p)
    (inc : Q ⊆ actual G p i) (q : G.IsNClique 5 Q) (yq : y ∈ Q) : Permitted G Q y := by
  obtain ⟨tf,u,_,ne,A,five,eq⟩ := e
  have data := mem_freeRows.mp (mem_sdiff.mp tf).1
  have six : G.IsNClique 6 (actual G p i) := ⟨g.terminal.actual_clique m g.toReady i,data.2.1⟩
  exact edge_permissions m five six (by rw [eq,card_pair ne])
    (show t ∈ A ∩ actual G p i by rw [eq]; simp) (actual_small m g.toReady data.1) inc q yq

theorem Ordinary.designated (a : Ordinary G q i x R) (m : Reverse.Minimum G)
    (b : Best G p q) : Designates G p i x := by
  obtain ⟨mem,active,sub⟩ := a.reference m b
  have g := b.first.toStable
  have size := (a.record (b.stable m).toGood).four.card_eq
  apply g.assigned_index m mem
  by_cases sel : Selected G p i
  · have two := g.inter_two m sub (free_subset G p i) size sel.2
    have choice : ∃ y ∈ R ∩ freeRows G p i,
        Permitted G (insert x R) y ∧ y ∉ omission G p i := by
      rcases (omission G p i).eq_empty_or_nonempty with empty | ⟨t,hit⟩
      · obtain ⟨y,h,ok⟩ := permission_in m a.unique.five
          (inter_subset_left.trans (subset_insert _ _)) two
        exact ⟨y,h,ok,by simp [empty]⟩
      have le := omission_le G p i
      obtain ⟨y,h,out⟩ := exists_mem_notMem_of_card_lt_card (le.trans_lt two)
      exact ⟨y,h,(omission_spec hit).permission m g (insert_subset mem sub) a.unique.five
        (mem_insert_of_mem (mem_inter.mp h).1),out⟩
    obtain ⟨y,h,ok,out⟩ := choice
    obtain ⟨yr,yf⟩ := mem_inter.mp h
    exact a.designated_of_release m b yr ok
      ⟨active,sub yr,.inr (.inr ⟨sel,mem_sdiff.mpr ⟨yf,out⟩⟩)⟩ (fun _ => yf)
  obtain ⟨U,z,lab⟩ := g.current_label m mem
  have old := g.left.label _ _ _ lab
  have two := g.inter_two m sub (actual_in .refl lab) size old.four.card_eq.ge
  obtain ⟨y,h,ok⟩ := permission_in m a.unique.five
    (inter_subset_left.trans (subset_insert _ _)) two
  obtain ⟨yr,yu⟩ := mem_inter.mp h
  exact a.designated_of_release m b yr ok ⟨active,sub yr,.inl (old.sub yu)⟩
    (fun choose => (sel choose).elim)

theorem Ordinary.unique_side (a : Ordinary G q i x R) (m : Reverse.Minimum G)
    (b : Best G p q) : ¬ ∃ j T, Ordinary G q.flip j x T := by
  rintro ⟨j,T,other⟩
  exact disjoint_left.mp (b.first.toStable.disjoint_designations m)
    (mem_assigned.mpr ⟨i,a.designated m b⟩) (mem_assigned.mpr ⟨j,other.designated m b.flip⟩)

theorem Ordinary.degrees (a : Ordinary G q i x R) (m : Reverse.Minimum G)
    (b : Best G p q) : degIn G q.B x = 4 ∧ degIn G q.H x = 5 := by
  have g := b.stable m
  have left := g.primary.hole_lower a.hole
  have right := g.primary.flip.hole_lower a.hole.flip
  have high := (degIn_le_degree (G := G) (q.B ∪ q.H) x).trans (m.degree_le x)
  rw [degIn_union g.primary.disj] at high
  have ne : degIn G q.H x ≠ 4 := fun degree =>
    a.unique_side m b (g.flip.toReady.ordinary_four m a.hole.flip degree)
  omega

theorem Best.ordinary_side (b : Best G p q) (m : Reverse.Minimum G) (hole : Hole q.B q.H x) :
    (∃ i R, Ordinary G q i x R) ∨ ∃ j T, Ordinary G q.flip j x T := by
  have g := b.stable m
  have left := g.primary.hole_lower hole
  have right := g.primary.flip.hole_lower hole.flip
  have high := (degIn_le_degree (G := G) (q.B ∪ q.H) x).trans (m.degree_le x)
  rw [degIn_union g.primary.disj] at high
  by_cases four : degIn G q.B x = 4
  · exact .inl (g.toReady.ordinary_four m hole four)
  have other : degIn G q.H x = 4 := by omega
  exact .inr (g.flip.toReady.ordinary_four m hole.flip other)

end BK9.V3.Partition
