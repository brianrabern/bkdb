import Branch.Full

/-! Filling a triangle after its common neighbours have received repeated colours. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)}


theorem fill (hM : Hyp E) {E₁ : Finset (Finset V)} (h₁ : E₁ ⊆ E)
    {Q P : Finset V} (sz : Q.card = 3) (dj : Disjoint Q P)
    (adj : ∀ u ∈ Q, ∀ v ∈ Q ∪ P, u ≠ v → ({u,v} : Finset V) ∈ E)
    (rem : ∀ u ∈ Q, Rem E 5 u) (low : ∃ u ∈ Q, hdeg E u = 5)
    {c : V → ℕ} (hc1 : ∀ v, c v < 5) (rep : (P.image c).card < P.card)
    (hc2 : ∀ e ∈ E₁, Disjoint e Q → ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b) :
    HCol E₁ 5 := by
  have bound (u) (hu : u ∈ Q) : 8 ≤ (range 5 \ blockedAt E₁ Q c u).card + hdeg E u := by
    have sub : blockedAt E₁ Q c u ⊆ range 5 := fun d hd => mem_range.mpr (mem_blockedAt.mp hd).1
    have l := card_sdiff_add_card_eq_card sub
    rw [card_range] at l
    have h : blockedAt E₁ Q c u ⊆ P.image c ∪ ((qrest E (Q ∪ P) u).image fun e => c (pick u e)) := by
      intro d hd
      obtain ⟨-, e, he, heQ, hall⟩ := mem_blockedAt.mp hd
      by_cases t : Disjoint e P
      · apply mem_union_right
        obtain ⟨hp1,hp2⟩ := pick_spec (hM.wf _ (h₁ he)) (mem_of_inter_eq heQ)
        refine mem_image.mpr ⟨e,mem_qrest_of_inter (h₁ he) ?_,hall _ hp1 hp2⟩
        rw [inter_union_distrib_left,heQ,disjoint_iff_inter_eq_empty.mp t,union_empty]
      · obtain ⟨v,m,n⟩ := not_disjoint_iff.mp t
        exact mem_union_left _ (mem_image.mpr ⟨v,n,hall v m (fun e => disjoint_left.mp dj hu (e ▸ n))⟩)
    have a := (card_le_card h).trans (card_union_le _ _)
    have b := card_image_le (s := qrest E (Q ∪ P) u) (f := fun e => c (pick u e))
    have d := rest_card (mem_union_left P hu) (adj u hu)
    rw [card_union_of_disjoint dj] at d
    omega
  have hall : ∀ K' ⊆ Q, K'.card ≤ (K'.biUnion fun u => range 5 \ blockedAt E₁ Q c u).card := by
    intro K hK
    have hle := card_le_card hK
    have one (u) (hu : u ∈ K) := (bound _ (hK hu)).trans (Nat.add_le_add_right
      (card_le_card (subset_biUnion_of_mem (fun u => range 5 \ blockedAt E₁ Q c u) hu)) _)
    by_cases e : Q.card ≤ K.card
    · obtain ⟨u,m,n⟩ := low
      have := one u (by rw [eq_of_subset_of_card_le hK e]; exact m)
      omega
    rcases K.eq_empty_or_nonempty with rfl|⟨u,hu⟩
    · simp
    have := one _ hu
    have := hM.deg6 _ (rem u (hK hu))
    omega
  obtain ⟨γ, hγ1, hγ2⟩ := clique_sdr hall
  have hγ : ∀ u ∈ Q, γ u < 5 ∧ γ u ∉ blockedAt E₁ Q c u := by
    intro u hu
    have := hγ1 u hu
    simp only [mem_sdiff, mem_range] at this
    exact this
  refine ⟨fun v => if v ∈ Q then γ v else c v, fun v => ?_, fun e he => ?_⟩
  · by_cases hv : v ∈ Q
    · simp only [hv, ite_true]
      exact (hγ v hv).1
    · simp only [hv, ite_false]
      exact hc1 v
  · by_cases hd : Disjoint e Q
    · obtain ⟨a, ha, b, hb, hab⟩ := hc2 e he hd
      refine ⟨a, ha, b, hb, ?_⟩
      have haQ : a ∉ Q := fun h => disjoint_left.mp hd ha h
      have hbQ : b ∉ Q := fun h => disjoint_left.mp hd hb h
      simp only [haQ, hbQ, ite_false]
      exact hab
    · obtain ⟨u, hue, huQ⟩ := not_disjoint_iff.mp hd
      by_cases h2 : ∃ u' ∈ e, u' ∈ Q ∧ u' ≠ u
      · -- two clique vertices in the edge
        obtain ⟨u', hu'e, hu'Q, hne⟩ := h2
        refine ⟨u', hu'e, u, hue, ?_⟩
        simp only [hu'Q, huQ, ite_true]
        exact fun h => hne (hγ2 (mem_coe.mpr hu'Q) (mem_coe.mpr huQ) h)
      · -- the edge meets the clique only in `u`
        have h2' : ∀ x ∈ e, x ∈ Q → x = u := by
          intro x hx hxQ
          by_contra hxu
          exact h2 ⟨x, hx, hxQ, hxu⟩
        have heQ : e ∩ Q = {u} := by
          ext x
          simp only [mem_inter, mem_singleton]
          constructor
          · rintro ⟨hx, hxQ⟩
            exact h2' x hx hxQ
          · rintro rfl
            exact ⟨hue, huQ⟩
        obtain ⟨hp1, hp2⟩ := pick_spec (hM.wf e (h₁ he)) hue
        have hpQ : pick u e ∉ Q := fun h => hp2 (h2' _ hp1 h)
        by_cases hall' : ∀ s ∈ e, s ≠ u → c s = c (pick u e)
        · refine ⟨u, hue, pick u e, hp1, ?_⟩
          simp only [huQ, hpQ, ite_true, ite_false]
          intro h
          exact (hγ u huQ).2 (mem_blockedAt.mpr ⟨(hγ u huQ).1, e, he, heQ, fun s hs hsu =>
            (hall' s hs hsu).trans h.symm⟩)
        · have hex : ∃ s ∈ e, s ≠ u ∧ c s ≠ c (pick u e) := by
            by_contra hnex
            refine hall' fun s hs hsu => ?_
            by_contra hcs
            exact hnex ⟨s, hs, hsu, hcs⟩
          obtain ⟨s, hs, hsu, hcs⟩ := hex
          have hsQ : s ∉ Q := fun h => hsu (h2' s hs h)
          refine ⟨s, hs, pick u e, hp1, ?_⟩
          simp only [hsQ, hpQ, ite_false]
          exact hcs

end BK9.Branch
