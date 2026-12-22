import Reverse.Minimum

/-! Splits in A-089 §1. D determines H up to equality by complementation.
The hole belongs to H. A vertex of H is removable when its omission suffices. -/
open Finset
namespace BK9.Reverse
open K6Free

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D H : Finset V} {x y z : V}

def Split (G : SimpleGraph V) (D : Finset V) : Prop :=
  ColOn G D 5 ∧ (removable G Dᶜ 3).Nonempty

def MaxSplit (G : SimpleGraph V) (D : Finset V) : Prop :=
  Split G D ∧ ∀ E, Split G E → D.card ≤ E.card

omit [DecidableRel G.Adj] in
theorem split_iff : Split G D ↔ ∃ x R, Feasible G univ x D R := by
  constructor
  · rintro ⟨hd,y,hy⟩
    obtain ⟨h1,h2⟩ := mem_removable.mp hy
    refine ⟨y, Dᶜ.erase y, mem_univ _, ?_, ?_, hd, h2⟩
    · ext v
      simp only [mem_union, mem_erase, mem_compl, mem_univ, and_true] at *
      grind
    · exact disjoint_left.mpr fun v hv hv' => (mem_compl.mp (mem_erase.mp hv').2) hv
  · rintro ⟨x,R,hf⟩
    have hcmp : Dᶜ = insert x R := by
      ext v
      have hv := mem_univ v
      have hx := hf.notMem_left
      have hs : v ∈ D → v ∈ R → False := fun h => disjoint_left.mp hf.2.2.1 h
      rw [← hf.union_insert_right, mem_union, mem_insert] at hv
      rw [mem_compl, mem_insert]
      grind
    refine ⟨hf.2.2.2.1, x, mem_removable.mpr ?_⟩
    rw [hcmp,erase_insert hf.notMem_right]
    exact ⟨mem_insert_self .., hf.2.2.2.2⟩

omit [DecidableRel G.Adj] in
theorem Split.feasible (s : Split G D) (hy : y ∈ removable G Dᶜ 3) :
    Feasible G univ y D (Dᶜ.erase y) := by
  obtain ⟨h1,h2⟩ := mem_removable.mp hy
  refine ⟨mem_univ _, ?_, ?_, s.1, h2⟩
  · ext v
    simp only [mem_union, mem_erase, mem_compl, mem_univ, and_true] at *
    grind
  · exact disjoint_left.mpr fun v hv hv' => (mem_compl.mp (mem_erase.mp hv').2) hv

theorem Minimum.maxSplit (g : Minimum G) : ∃ D, MaxSplit G D := by
  classical
  obtain ⟨x,D,R,h⟩ := exists_optimal g.crit
  let T := univ.filter (Split G)
  have hd : D ∈ T := mem_filter.mpr ⟨mem_univ _, split_iff.mpr ⟨x,R,h.1⟩⟩
  obtain ⟨E,he,hm⟩ := exists_min_image T card ⟨D,hd⟩
  exact ⟨E, (mem_filter.mp he).2, fun F hf => hm _ (mem_filter.mpr ⟨mem_univ _,hf⟩)⟩

theorem Split.not_three (s : Split G D) (g : Minimum G) : ¬ ColOn G Dᶜ 3 := by
  intro hc
  exact g.crit.1 (by simpa using colOn_union_add s.1 hc)

theorem Split.not_five (s : Split G D) (g : Minimum G) (hy : y ∈ removable G Dᶜ 3) :
    ¬ ColOn G (insert y D) 5 := (s.feasible hy).not_colOn_left g.crit

theorem Split.degree (s : Split G D) (g : Minimum G) (hy : y ∈ removable G Dᶜ 3) :
    3 ≤ degIn G Dᶜ y ∧ degIn G Dᶜ y ≤ 4 := by
  have h := s.feasible hy
  have a := h.three_le g.crit
  have b := h.five_le g.crit
  have c := h.degIn_add_le.trans (g.degree_le y)
  rw [degIn_erase_self] at a c
  omega

omit [DecidableRel G.Adj] in
theorem MaxSplit.exchange (s : MaxSplit G D) (hy : y ∈ removable G Dᶜ 3)
    (hz : z ∈ removable G (insert y D) 5) : MaxSplit G ((insert y D).erase z) := by
  obtain ⟨h1,h2⟩ := mem_removable.mp hz
  have h := s.1.feasible hy
  refine ⟨split_iff.mpr ⟨z, _, h.move_left h1 h2⟩, fun E he => ?_⟩
  rw [card_erase_of_mem h1,card_insert_of_notMem h.notMem_left]
  exact s.2 E he

omit [DecidableRel G.Adj] in
theorem MaxSplit.cannot_add (s : MaxSplit G D) (hy : y ∈ removable G Dᶜ 3)
    (hx : x ∈ D) : ¬ ColOn G (insert x (Dᶜ.erase y)) 3 := by
  intro hc
  have hxy := (s.1.feasible hy).notMem_left
  have hm := s.2 (D.erase x) ⟨s.1.1.mono (erase_subset ..), y, mem_removable.mpr
    ⟨mem_compl.mpr (fun h => hxy (mem_erase.mp h).2), hc.mono (by
      intro w hw
      simp only [mem_erase, mem_compl, mem_insert] at *
      grind)⟩⟩
  exact (card_lt_card (erase_ssubset hx)).not_ge hm

theorem MaxSplit.delta (s : MaxSplit G D) (g : Minimum G) (hy : y ∈ removable G Dᶜ 3)
    (hx : x ∈ insert y D) : degIn G (insert y D) x ≤ 6 := by
  have h := s.1.feasible hy
  have hab : x ∉ Dᶜ.erase y := by
    simp only [mem_insert, mem_erase, mem_compl] at *
    grind
  have hc : ¬ ColOn G (insert x (Dᶜ.erase y)) 3 := by
    rcases mem_insert.mp hx with rfl | hm
    · exact h.not_colOn_right g.crit
    · exact s.cannot_add hy hm
  have hl : 3 ≤ degIn G (Dᶜ.erase y) x := by
    by_contra! hlt
    apply hc
    apply colOn_of_degIn_lt (v := x)
    · rw [erase_insert hab]; exact h.2.2.2.2
    · rwa [degIn_insert_self]
  have hd : Disjoint (insert y D) (Dᶜ.erase y) := by
    rw [disjoint_left]; simp; grind
  have hu := (degIn_le_degree (G := G) (insert y D ∪ Dᶜ.erase y) x).trans (g.degree_le x)
  rw [degIn_union hd] at hu
  omega

theorem MaxSplit.delta_D (s : MaxSplit G D) (g : Minimum G) (hx : x ∈ D) : degIn G D x ≤ 6 := by
  obtain ⟨y,hy⟩ := s.1.2
  exact (degIn_mono (subset_insert y D) x).trans (s.delta g hy (mem_insert_of_mem hx))

end BK9.Reverse
