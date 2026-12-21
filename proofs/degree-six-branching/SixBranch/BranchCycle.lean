import SixBranch.BranchBasics

/-! The structure forced by a low-vertex edge budget.
A minimal non-bipartite set of lows has no edges to the other lows. Each of its
vertices sees a triangle among the highs, and at least two disjoint triangles
occur. Nothing in this module assumes the Kostochka–Yancey estimate. -/

open Finset BK9 BK9.GallaiForest

namespace BranchSix

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H D Z : Finset V}

structure Split (G : SimpleGraph V) [DecidableRel G.Adj] (H D : Finset V) : Prop where
  disj : Disjoint H D
  notFive : ¬ ColOn G (H ∪ D) 5
  six : ∀ x ∈ H, degIn G (H ∪ D) x = 6
  five : ∀ x ∈ D, degIn G (H ∪ D) x = 5
  two : ∀ x ∈ H, degIn G H x ≤ 2
  budget : vol G D ≤ 10

namespace Split

variable (s : Split G H D)
include s

theorem highCol : ColOn G H 3 := bounded fun x hx => Nat.lt_succ_of_le (s.two x hx)

theorem core : ∃ Z ⊆ D, Crit G 2 Z := by
  exact exists_crit D (fun hd => s.notFive (separate s.highCol hd))

theorem missingImpossible {x : V} (hx : x ∈ D) (hb : ColOn G (D.erase x) 2)
    {c : V → ℕ} (hc : Proper G H 3 c) :
    3 ≤ ((anchors G H x).image c).card := by
  by_contra! h
  obtain ⟨i, hi, hf⟩ := exists_mem_notMem_of_card_lt_card
    (show ((anchors G H x).image c).card < (range 3).card by simpa)
  have hcol := addVertex hc (x := x) (mem_range.mp hi)
    (fun y hy hxy heq => hf (mem_image.mpr ⟨y, mem_anchors.mpr ⟨hy, hxy⟩, heq⟩))
  apply s.notFive
  have eq : insert x H ∪ D.erase x = H ∪ D := by
    ext y
    simp only [mem_insert, mem_union, mem_erase]
    by_cases hy : y = x
    · subst y; tauto
    · tauto
  rw [← eq]
  exact separate ⟨_, hcol⟩ hb

theorem lowTwo (x : V) (hx : x ∈ D) : degIn G D x ≤ 2 := by
  by_contra! h
  have hb : ColOn G (D.erase x) 2 := bipartite (by
    have := vol_erase (G := G) hx
    have := s.budget
    omega)
  obtain ⟨c, hc⟩ := s.highCol
  have h3 := s.missingImpossible hx hb (c := c) hc
  have h4 : ((anchors G H x).image c).card ≤ degIn G H x := card_image_le
  have h5 := s.five x hx
  rw [degIn_union s.disj] at h5
  omega

variable (hz : Z ⊆ D) (crit : Crit G 2 Z)
include hz crit

theorem regular (x : V) (hx : x ∈ Z) :
    degIn G Z x = 2 ∧ degIn G D x = 2 ∧ degIn G H x = 3 := by
  have h1 := crit.le_degIn hx
  have h2 := degIn_mono (G := G) hz x
  have h3 := s.lowTwo x (hz hx)
  have h4 := s.five x (hz hx)
  rw [degIn_union s.disj] at h4
  omega

theorem isolated (x : V) (hx : x ∈ Z) (y : V) (hy : y ∈ D \ Z) : ¬ G.Adj x y := by
  intro h
  have h1 := s.regular hz crit x hx
  have h2 := degIn_mono (G := G) (show Z ⊆ D.erase y from fun _ ht =>
    mem_erase.mpr ⟨by rintro rfl; exact (mem_sdiff.mp hy).2 ht, hz ht⟩) x
  have h3 := degIn_erase_lt (mem_sdiff.mp hy).1 h
  omega

theorem volCore : 6 ≤ vol G Z := by
  obtain ⟨x, hx⟩ := crit.nonempty
  have h1 := CutIdentity.degIn_lt (G := G) hx
  have h2 := (s.regular hz crit x hx).1
  have h3 : vol G Z = Z.card * 2 := by
    unfold vol
    rw [sum_congr rfl (fun v hv => (s.regular hz crit v hv).1)]
    simp
  omega

theorem residual : vol G (D \ Z) + 6 ≤ vol G D := by
  have hd : Disjoint Z (D \ Z) := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
  have h := vol_split (G := G) hd
  rw [union_sdiff_of_subset hz] at h
  have := s.volCore hz crit
  omega

theorem deleteCore {x : V} (hx : x ∈ Z) : ColOn G (D.erase x) 2 := by
  obtain ⟨c, hc⟩ := crit.2 x hx
  obtain ⟨d, hd⟩ := bipartite (G := G) (S := D \ Z) (by
    have := s.residual hz crit
    have := s.budget
    omega)
  have hp := combine (G := G) (k := 2) (A := Z.erase x) (B := D \ Z) (c := c) (d := d) hc hd
    (fun u hu v hv huv => (s.isolated hz crit u (mem_erase.mp hu).2 v hv huv).elim)
  refine ColOn.mono ⟨_, hp⟩ ?_
  intro y hy
  obtain ⟨hn, hm⟩ := mem_erase.mp hy
  by_cases ht : y ∈ Z
  · exact mem_union_left _ (mem_erase.mpr ⟨hn, ht⟩)
  · exact mem_union_right _ (mem_sdiff.mpr ⟨hm, ht⟩)

theorem triangle {x : V} (hx : x ∈ Z) : CliqueOn G (anchors G H x) := by
  intro a ha b hb hab
  by_contra hn
  have hab' : ({a,b} : Finset V) ⊆ H := by
    intro t ht
    rcases mem_insert.mp ht with h | h
    · rw [h]; exact (mem_anchors.mp ha).1
    · rw [mem_singleton.mp h]; exact (mem_anchors.mp hb).1
  have hp : Proper G {a,b} 3 (fun _ => 0) := by
    refine ⟨fun _ _ => Nat.zero_lt_succ 2, ?_⟩
    intro u hu v hv huv
    simp only [mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (huv.ne rfl).elim
    · exact (hn huv).elim
    · exact (hn huv.symm).elim
    · exact (huv.ne rfl).elim
  obtain ⟨c, hc, hagree⟩ := greedy hp hab' (fun v hv _ => Nat.lt_succ_of_le (s.two v hv))
  have hmin := s.missingImpossible (hz hx) (s.deleteCore hz crit hx) hc
  have hcard : (anchors G H x).card = 3 := (s.regular hz crit x hx).2.2
  have hi := card_image_iff.mp (le_antisymm card_image_le (hcard ▸ hmin :
    (anchors G H x).card ≤ ((anchors G H x).image c).card))
  exact hab (hi ha hb ((hagree a (by simp)).trans (hagree b (by simp)).symm))

/-- Each triangle is a whole component of the high subgraph. -/
theorem triangleComponent {x a : V} (hx : x ∈ Z) (ha : a ∈ anchors G H x) :
    insert a (anchors G H a) = anchors G H x := by
  have hs : anchors G H x ⊆ insert a (anchors G H a) := by
    intro b hb
    by_cases eq : b = a
    · exact mem_insert.mpr (Or.inl eq)
    exact mem_insert.mpr (.inr (mem_anchors.mpr
      ⟨(mem_anchors.mp hb).1, s.triangle hz crit hx a ha b hb (Ne.symm eq)⟩))
  apply Eq.symm
  apply eq_of_subset_of_card_le hs
  have h1 := card_insert_le a (anchors G H a)
  have h2 : (anchors G H a).card ≤ 2 := s.two a (mem_anchors.mp ha).1
  have h3 : (anchors G H x).card = 3 := (s.regular hz crit x hx).2.2
  omega

theorem distinctTriangles (hfree : G.CliqueFree 6) :
    ∃ x ∈ Z, ∃ y ∈ Z, Disjoint (anchors G H x) (anchors G H y) := by
  obtain ⟨x, hx⟩ := crit.nonempty
  by_contra! h
  let T := anchors G H x
  have teq : ∀ y ∈ Z, anchors G H y = T := by
    intro y hy
    obtain ⟨a, ha, hb⟩ := not_disjoint_iff.mp (h x hx y hy)
    exact (s.triangleComponent hz crit hy hb).symm.trans (s.triangleComponent hz crit hx ha)
  have tc : T.card = 3 := (s.regular hz crit x hx).2.2
  have ht := s.triangle hz crit hx
  have htz : Disjoint T Z := s.disj.mono (filter_subset _ _) hz
  have cross : ∀ y ∈ Z, ∀ a ∈ T, G.Adj y a := by
    intro y hy a ha
    rw [← teq y hy] at ha
    exact (mem_anchors.mp ha).2
  have small : Z.card ≤ 4 := by
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < T.card by omega)
    have h1 := s.six a (mem_anchors.mp ha).1
    have h2 := ht.degIn_add_one ha
    have h3 := degIn_mono (G := G) (show T ⊆ H from filter_subset _ _) a
    have h4 : Z.card ≤ degIn G D a := card_le_card (fun y hy =>
      mem_anchors.mpr ⟨hz hy, (cross y hy a ha).symm⟩)
    rw [degIn_union s.disj] at h1
    change degIn G T a + 1 = T.card at h2
    omega
  have hzcl : CliqueOn G Z := by
    have hGallai := lowGallai G 2 Z crit
    rcases hGallai Z (fun z hz' => mem_filter.mpr ⟨hz', (s.regular hz crit z hz').1⟩)
      (criticalTwo crit) with hg | hg
    · exact hg
    obtain ⟨⟨j,hj⟩, hlo, _⟩ := hg
    have hc : Z.card = 3 := by omega
    intro a ha b hb hab
    have heq : anchors G Z a = Z.erase a := by
      apply eq_of_subset_of_card_le (fun z hz' =>
        mem_erase.mpr ⟨(mem_anchors.mp hz').2.ne', (mem_anchors.mp hz').1⟩)
      rw [card_erase_of_mem ha, hc]
      exact (s.regular hz crit a ha).1.ge
    exact (mem_anchors.mp (heq.symm ▸ mem_erase.mpr ⟨hab.symm, hb⟩ :
      b ∈ anchors G Z a)).2
  have hc := hzcl.degIn_add_one hx
  have h2 := (s.regular hz crit x hx).1
  apply hfree (T ∪ Z)
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact ht a ha b hb hab
    · exact (cross b hb a ha).symm
    · exact cross a ha b hb
    · exact hzcl a ha b hb hab
  · rw [card_union_of_disjoint htz]
    omega

end Split

end BranchSix
