import Reverse.Restore

/-! A-089 §4 and reverse 006 §1. A non-removable member of the unique
six-clique forces all five other links into the largest retained set. -/
open Finset
namespace BK9.Reverse
open K6Free

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q O P J : Finset V} {X : Finset (Finset V)} {x y z r : V}

/-- A list extension in which each row of P has at most one prohibition. -/
theorem row_extension {c : V → ℕ} (hc : ∀ a ∈ O, c a < 5)
    (ha : ∀ a ∈ O, ∀ b ∈ O, G.Adj a b → c a ≠ c b)
    (size : P.card = 5) (cap : ∀ p ∈ P, degIn G O p ≤ 1)
    (spare : ∀ d ∈ range 5, ∃ p ∈ P, ∀ x ∈ anchors G O p, c x ≠ d) :
    ColOn G (P ∪ O) 5 := by
  let L := fun p => range 5 \ (anchors G O p).image c
  have hall : ∀ T ⊆ P, T.card ≤ (T.biUnion L).card := by
    intro T ht
    rcases T.eq_empty_or_nonempty with rfl|hne
    · simp
    by_cases eq : T = P
    · subst T
      rw [size,← card_range 5]
      apply card_le_card
      intro d hd
      obtain ⟨p,hp,h⟩ := spare d hd
      refine mem_biUnion.mpr ⟨p,hp,mem_sdiff.mpr ⟨hd,?_⟩⟩
      intro hi
      obtain ⟨v,hv,e⟩ := mem_image.mp hi
      exact h v hv e
    · obtain ⟨p,hp⟩ := hne
      have lt := card_lt_card (ssubset_of_subset_of_ne ht eq)
      have hi : ((anchors G O p).image c).card ≤ 1 := card_image_le.trans (cap p (ht hp))
      have h := le_card_sdiff ((anchors G O p).image c) (range 5)
      rw [card_range] at h
      exact (show T.card ≤ (L p).card from by unfold L; omega).trans
        (card_le_card (fun _ hv => mem_biUnion.mpr ⟨p,hp,hv⟩))
  obtain ⟨f,hf,inj⟩ := Hyper.clique_sdr hall
  have safe : ∀ a ∈ P, ∀ b ∈ O, G.Adj a b → f a ≠ c b := by
    intro a h b g e he
    exact (mem_sdiff.mp (hf a h)).2 (mem_image.mpr ⟨b,mem_anchors.mpr ⟨g,e⟩,he.symm⟩)
  refine ⟨fun v => if v ∈ P then f v else c v, ?_, ?_⟩
  · intro a h
    by_cases b : a ∈ P
    · simpa only [b,ite_true] using mem_range.mp (mem_sdiff.mp (hf _ b)).1
    · simpa only [b,ite_false] using hc a ((mem_union.mp h).resolve_left b)
  · intro a h b g e
    by_cases u : a ∈ P <;> by_cases v : b ∈ P <;> simp only [u,v,ite_true,ite_false]
    · exact fun he => e.ne (inj u v he)
    · exact safe _ u _ ((mem_union.mp g).resolve_left v) e
    · exact (safe _ v _ ((mem_union.mp h).resolve_left u) e.symm).symm
    · exact ha _ ((mem_union.mp h).resolve_left u) _ ((mem_union.mp g).resolve_left v) e

/-- Failure forces the same colour at every exterior endpoint. -/
theorem row_failure {c : V → ℕ} (hc : ∀ a ∈ O, c a < 5)
    (ha : ∀ a ∈ O, ∀ b ∈ O, G.Adj a b → c a ≠ c b)
    (size : P.card = 5) (cap : ∀ p ∈ P, degIn G O p ≤ 1)
    (hn : ¬ ColOn G (P ∪ O) 5) :
    ∃ d, ∀ p ∈ P, (anchors G O p).Nonempty ∧ ∀ x ∈ anchors G O p, c x = d := by
  by_contra! no
  apply hn
  apply row_extension hc ha size cap
  intro d _
  obtain ⟨p,hp,h⟩ := no d
  refine ⟨p,hp,fun x hx he => ?_⟩
  have u : ∀ v ∈ anchors G O p, c v = d := by
    intro v hv
    rw [card_le_one.mp (cap p hp) _ hv _ hx,he]
  grind [Finset.Nonempty]

structure UniqueSix (G : SimpleGraph V) [DecidableRel G.Adj] (J Q : Finset V) : Prop where
  sub : Q ⊆ J
  six : G.IsNClique 6 Q
  uniq : ∀ R ⊆ J, G.IsNClique 6 R → R = Q
  delta : ∀ x ∈ J, degIn G J x ≤ 6
  col : ColOn G (J \ Q) 5

namespace UniqueSix

theorem cap (h : UniqueSix G J Q) (hx : x ∈ Q) : degIn G (J \ Q) x ≤ 1 := by
  have h₀ := degIn_union (G := G) (disjoint_sdiff (s := Q) (t := J)) x
  rw [union_sdiff_of_subset h.sub] at h₀
  have := h.delta x (h.sub hx)
  have := clique_deg h.six hx
  omega

theorem fail (h : UniqueSix G J Q) (hr : r ∈ Q) (hn : r ∉ removable G J 5)
    {c : V → ℕ} (hc : ∀ a ∈ J \ Q, c a < 5)
    (ha : ∀ a ∈ J \ Q, ∀ b ∈ J \ Q, G.Adj a b → c a ≠ c b) :
    ∃ d, ∀ p ∈ Q.erase r, (anchors G (J \ Q) p).Nonempty ∧
      ∀ x ∈ anchors G (J \ Q) p, c x = d := by
  have size := card_erase_add_one hr
  have := h.six.card_eq
  apply row_failure hc ha (by omega) (fun p hp => h.cap (mem_erase.mp hp).2)
  intro hcol
  apply hn
  refine mem_removable.mpr ⟨h.sub hr,hcol.mono ?_⟩
  intro v hv
  simp only [mem_erase,mem_union,mem_sdiff] at *
  tauto

theorem other_endpoint (h : UniqueSix G J Q) (hr : r ∈ Q) (hx : x ∈ J \ Q) :
    ∃ b ∈ Q.erase r, ¬ G.Adj b x := by
  by_contra! hn
  have h5 : G.IsNClique 5 (Q.erase r) := by
    refine ⟨fun a ha b hb => h.six.isClique (mem_erase.mp ha).2 (mem_erase.mp hb).2,?_⟩
    have := card_erase_add_one hr
    have := h.six.card_eq
    omega
  have e := h.uniq (insert x (Q.erase r))
    (insert_subset_iff.mpr ⟨(mem_sdiff.mp hx).1,(erase_subset ..).trans h.sub⟩)
    (h5.insert (fun b hb => (hn b hb).symm))
  exact (mem_sdiff.mp hx).2 (e ▸ mem_insert_self ..)

theorem links_retained (h : UniqueSix G J Q) (m : Marks G (J \ Q) X)
    (hr : r ∈ Q) (hn : r ∉ removable G J 5) (hp : y ∈ Q.erase r) :
    ∃ a ∈ keep (J \ Q) X, G.Adj y a := by
  obtain ⟨d,c,a⟩ := h.col
  obtain ⟨_,f⟩ := h.fail hr hn c a
  obtain ⟨u,hu⟩ := (f y hp).1
  obtain ⟨ho,he⟩ := mem_anchors.mp hu
  by_cases hcut : u ∈ cut X
  · obtain ⟨b,hb,hbu⟩ := h.other_endpoint hr ho
    obtain ⟨v,hv⟩ := (f b hb).1
    have ne : u ≠ v := by rintro rfl; exact hbu (mem_anchors.mp hv).2
    obtain ⟨g,g1,g2,ng⟩ := m.inequality (h.col.mono sdiff_subset) hcut (mem_anchors.mp hv).1 ne
    obtain ⟨_,h'⟩ := h.fail hr hn g1 g2
    exact (ng (((h' y hp).2 u hu).trans ((h' b hb).2 v hv).symm)).elim
  · exact ⟨u,mem_sdiff.mpr ⟨ho,hcut⟩,he⟩

theorem five_links (h : UniqueSix G J Q) (m : Marks G (J \ Q) X)
    (hr : r ∈ Q) (hn : r ∉ removable G J 5) : 5 ≤ links G Q (keep (J \ Q) X) := by
  have hc : (Q.erase r).card = 5 := by
    have := card_erase_add_one hr
    have := h.six.card_eq
    omega
  calc
    5 = ∑ _p ∈ Q.erase r, 1 := by simp [hc]
    _ ≤ links G (Q.erase r) (keep (J \ Q) X) :=
      sum_le_sum (fun _ hp => degIn_pos_iff.mpr (h.links_retained m hr hn hp))
    _ ≤ _ := links_mono G (erase_subset ..) Subset.rfl

end UniqueSix
end BK9.Reverse
