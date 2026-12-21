import SixBranch.BranchCycle

/-! Recolour one vertex in a high triangle with the fourth colour. This makes
the degree lists on the low cycle different. At most one extra low edge is
present by the sharpened budget, so the recoloured vertex can be chosen to
miss a specified endpoint of that edge. -/

open Finset BK9 BK9.GallaiForest

namespace BranchSix

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H D Z R U : Finset V}

/-- A set spanning at most one edge can be two-coloured, using a prescribed
colour only at vertices not adjacent to a suitably chosen member of U. -/
theorem paintRemainder (hr : vol G R ≤ 2) (hu : U.card = 6)
    (hdeg : ∀ v ∈ R, degIn G U v ≤ 5) :
    ∃ u ∈ U, ∃ c, Proper G R 5 c ∧
      (∀ v ∈ R, 3 ≤ c v) ∧ (∀ v ∈ R, G.Adj v u → c v ≠ 3) := by
  by_cases hex : ∃ x ∈ R, ∃ y ∈ R, G.Adj x y
  · obtain ⟨x, hx, y, hy, hxy⟩ := hex
    obtain ⟨u, hu', hn⟩ := exists_mem_notMem_of_card_lt_card
      (show (anchors G U x).card < U.card by rw [hu]; exact Nat.lt_succ_of_le (hdeg x hx))
    have hvol := vol_erase (G := G) hx
    have hp : 0 < degIn G R x := degIn_pos_iff.mpr ⟨y, hy, hxy⟩
    have no : ∀ a ∈ R.erase x, ∀ b ∈ R.erase x, ¬ G.Adj a b := by
      intro a ha b hb hab
      have := vol_erase (G := G) ha
      have : 0 < degIn G (R.erase x) a := degIn_pos_iff.mpr ⟨b, hb, hab⟩
      omega
    refine ⟨u, hu', fun v => if v = x then 3 else 4, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro v _
      dsimp only
      split <;> omega
    · intro a ha b hb hab
      dsimp only
      split_ifs with h1 h2 h2
      · exact (hab.ne (h1.trans h2.symm)).elim
      · decide
      · decide
      · exact (no a (mem_erase.mpr ⟨h1, ha⟩) b (mem_erase.mpr ⟨h2, hb⟩) hab).elim
    · intro v _
      dsimp only
      split <;> omega
    · intro v _ hv
      dsimp only
      split
      · subst v; exact (hn (mem_anchors.mpr ⟨hu', hv⟩)).elim
      · decide
  · push Not at hex
    obtain ⟨u, hu'⟩ := card_pos.mp (show 0 < U.card by omega)
    exact ⟨u, hu', fun _ => 4, ⟨fun _ _ => by simp,
      fun a ha b hb hab => (hex a ha b hb hab).elim⟩,
      fun _ _ => by simp, fun _ _ _ => by simp⟩

namespace Split

variable (s : Split G H D) (hz : Z ⊆ D) (crit : Crit G 2 Z)
include s hz crit

theorem chooseChange (hfree : G.CliqueFree 6) (tight : 6 ≤ H.card → vol G D ≤ 8) :
    ∃ u ∈ H, (∃ x ∈ Z, G.Adj x u) ∧ (∃ y ∈ Z, ¬ G.Adj y u) ∧
    ∃ d, Proper G (D \ Z) 5 d ∧
      (∀ v ∈ D \ Z, 3 ≤ d v) ∧ (∀ v ∈ D \ Z, G.Adj v u → d v ≠ 3) := by
  obtain ⟨x, hx, y, hy, hd⟩ := s.distinctTriangles hz crit hfree
  let U := anchors G H x ∪ anchors G H y
  have hu : U.card = 6 := by
    rw [show U = _ from rfl, card_union_of_disjoint hd]
    change degIn G H x + degIn G H y = 6
    rw [(s.regular hz crit x hx).2.2, (s.regular hz crit y hy).2.2]
  have us : U ⊆ H := union_subset (filter_subset _ _) (filter_subset _ _)
  have hr : vol G (D \ Z) ≤ 2 := by
    have h1 := tight (hu ▸ card_le_card us)
    have h2 := s.residual hz crit
    omega
  obtain ⟨u, hU, d, hcol⟩ := paintRemainder hr hu (by
    intro v hv
    exact (degIn_mono (us.trans subset_union_left) v).trans (s.five v (mem_sdiff.mp hv).1).le)
  refine ⟨u, us hU, ?_, ?_, d, hcol⟩
  · rcases mem_union.mp hU with h | h
    · exact ⟨x, hx, (mem_anchors.mp h).2⟩
    · exact ⟨y, hy, (mem_anchors.mp h).2⟩
  · rcases mem_union.mp hU with h | h
    · exact ⟨y, hy, fun he => disjoint_left.mp hd h (mem_anchors.mpr ⟨us hU, he⟩)⟩
    · exact ⟨x, hx, fun he => disjoint_left.mp hd (mem_anchors.mpr ⟨us hU, he⟩) h⟩

/-- Nonuniform degree lists colour the entire core. -/
theorem paintCore {u : V} (hu : u ∈ H) (hit : ∃ x ∈ Z, G.Adj x u)
    (miss : ∃ y ∈ Z, ¬ G.Adj y u) {c : V → ℕ} (hc : c u = 3)
    (hc' : ∀ v ∈ H, v ≠ u → c v < 3) :
    ∃ e, Proper G Z 5 e ∧ ∀ z ∈ Z, ∀ a ∈ H, G.Adj z a → e z ≠ c a := by
  let L : V → Finset ℕ := fun z => range 5 \ (anchors G H z).image c
  have lb : ∀ z ∈ Z, degIn G Z z ≤ (L z).card := by
    intro z hz'
    have h1 := le_card_sdiff ((anchors G H z).image c) (range 5)
    have h2 : ((anchors G H z).image c).card ≤ degIn G H z := card_image_le
    rw [card_range] at h1
    have h3 := s.regular hz crit z hz'
    change 5 - _ ≤ (L z).card at h1
    omega
  have list : ListCol G Z L := by
    by_contra hn
    obtain ⟨K, hk⟩ := lists_equal (criticalTwo crit) crit.nonempty lb hn
    obtain ⟨x, hx, hxa⟩ := hit
    obtain ⟨y, hy, hb⟩ := miss
    have hm : 3 ∈ L y := by
      refine mem_sdiff.mpr ⟨mem_range.mpr (by decide), ?_⟩
      intro h
      obtain ⟨a, ha, heq⟩ := mem_image.mp h
      have ne : a ≠ u := by rintro rfl; exact hb (mem_anchors.mp ha).2
      exact (hc' a (mem_anchors.mp ha).1 ne).ne heq
    rw [(hk y hy).1, ← (hk x hx).1] at hm
    exact (mem_sdiff.mp hm).2 (mem_image.mpr ⟨u, mem_anchors.mpr ⟨hu, hxa⟩, hc⟩)
  obtain ⟨e, he, he'⟩ := list
  refine ⟨e, ⟨fun z hz' => mem_range.mp (mem_sdiff.mp (he z hz')).1, he'⟩, ?_⟩
  intro z hz' a ha hza heq
  exact (mem_sdiff.mp (he z hz')).2 (mem_image.mpr ⟨a, mem_anchors.mpr ⟨ha,hza⟩, heq.symm⟩)

theorem recolour (hfree : G.CliqueFree 6) (tight : 6 ≤ H.card → vol G D ≤ 8) : False := by
  obtain ⟨u, hu, hit, miss, d, hd, dlo, dmiss⟩ := s.chooseChange hz crit hfree tight
  obtain ⟨c, h1, h2⟩ := s.highCol
  let f : V → ℕ := fun x => if x = u then 3 else c x
  have fu : f u = 3 := by simp [f]
  have fother : ∀ v ∈ H, v ≠ u → f v < 3 := fun v hv h => by
    simp only [f, ite_eq_right h]; exact h1 v hv
  have fp : Proper G H 5 f := by
    refine ⟨fun v hv => ?_, ?_⟩
    · by_cases eq : v = u
      · rw [eq, fu]; decide
      have := fother v hv eq; omega
    intro a ha b hb hab
    by_cases he : a = u
    · rw [he, fu]
      exact (fother b hb (hab.ne' ∘ (fun h => h.trans he.symm))).ne.symm
    by_cases he' : b = u
    · rw [he', fu]
      exact (fother a ha he).ne
    simp only [f, ite_eq_right he, ite_eq_right he']
    exact h2 a ha b hb hab
  have hpd := combine fp hd (by
    intro a ha v hv had
    by_cases eq : a = u
    · subst a; rw [fu]; exact (dmiss v hv had.symm).symm
    exact ne_of_lt (lt_of_lt_of_le (fother a ha eq) (dlo v hv)))
  obtain ⟨e, ep, cross⟩ := s.paintCore hz crit hu hit miss fu fother
  have total := combine hpd ep (by
    intro a ha z hz' haz
    split
    · exact (cross z hz' a ‹_› haz.symm).symm
    · exact (s.isolated hz crit z hz' a ((mem_union.mp ha).resolve_left ‹_›) haz.symm).elim)
  rw [union_assoc, sdiff_union_of_subset hz] at total
  exact s.notFive ⟨_, total⟩

end Split
end BranchSix
