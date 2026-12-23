import CrossingOrientation

/-! # Crossing edges between lows and highs

The strict count needs just one independent side. Each low asks for
one incoming edge and each high for two. This also gives the estimate
used for Kostochka–Yancey, Lemma 44(ii) and Claim 49 at k = 5.
-/

namespace BK9.V3
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S A B D : Finset V} {v : V}

namespace CrossingExcess

theorem lost {R : V → V → Prop} [DecidableRel R] (adj : ∀ a b, R a b → G.Adj a b)
    {T : Finset V} (sub : T ⊆ D) (miss : ∀ a ∈ T, G.Adj v a ∧ ¬ R v a) :
    (D.filter (R v)).card + T.card ≤ degIn G D v := by
  have dis : Disjoint (D.filter (R v)) T :=
    Finset.disjoint_left.mpr fun _ hu hv => (miss _ hv).2 (mem_filter.mp hu).2
  rw [← card_union_of_disjoint dis]
  apply card_le_card
  intro a ha
  rcases mem_union.mp ha with u | u
  · obtain ⟨ha,e⟩ := mem_filter.mp u
    exact mem_anchors.mpr ⟨ha,adj _ _ e⟩
  · exact mem_anchors.mpr ⟨sub u,(miss _ u).1⟩

theorem impossible (m : CrossingExcess G A B) (crit : CriticalOn G S)
    (asub : A ⊆ S) (bsub : B ⊆ S)
    (low : ∀ a ∈ A, degIn G S a = 4) (degree : ∀ b ∈ B, degIn G S b = 5)
    (ind : (∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) ∨ (∀ a ∈ B, ∀ b ∈ B, ¬ G.Adj a b)) : False := by
  classical
  have dis : Disjoint A B := Finset.disjoint_left.mpr fun u ha hb => by
    have := low u ha
    have := degree u hb
    omega
  have sub := union_subset asub bsub
  have ne : (A ∪ B).Nonempty := by
    by_contra none
    have eq := not_nonempty_iff_eq_empty.mp none
    have := m.positive
    simp only [union_eq_empty] at eq
    simp [eq.1,eq.2] at this
  obtain ⟨f,inj,pick⟩ := m.select
  obtain ⟨X,Y,eq,o⟩ := orientation dis ind inj
  apply crit.crit.no_choosable sub ne
  intro L large
  apply o.list_col (show A ∪ B ⊆ X ∪ Y from eq.subset)
  intro u hu
  have bound := large u hu
  have total : degIn G S u = degIn G (A ∪ B) u + degIn G (S \ (A ∪ B)) u := by
    rw [← degIn_union disjoint_sdiff, union_sdiff_of_subset sub]
  rcases mem_union.mp hu with ha | hb
  · obtain ⟨v,hv,e,r⟩ := assigned_left dis pick ha
    have miss : ∀ a ∈ ({v} : Finset V), G.Adj u a ∧ ¬ arc G A B f u a := by
      simpa using And.intro e r
    have drop := lost o.adjacent (singleton_subset_iff.mpr (mem_union_right A hv)) miss
    rw [card_singleton] at drop
    have := low _ ha
    omega
  · obtain ⟨v,hv,e,r,ev⟩ := assigned_right dis pick hb false
    obtain ⟨w,hw,g,s,ew⟩ := assigned_right dis pick hb true
    have vw : v ≠ w := by
      intro eq
      have same := inj (show (u,false) ∈ requests A B by simp [requests,hb])
        (show (u,true) ∈ requests A B by simp [requests,hb])
        (ev.trans (by rw [eq,ew]))
      simp at same
    have pair : ({v,w} : Finset V) ⊆ A ∪ B :=
      insert_subset (mem_union_left _ hv) (singleton_subset_iff.mpr (mem_union_left _ hw))
    have miss : ∀ a ∈ ({v,w} : Finset V), G.Adj u a ∧ ¬ arc G A B f u a := by
      simp [e,r,g,s]
    have drop := lost o.adjacent pair miss
    rw [card_pair vw] at drop
    have := degree _ hb
    omega

end CrossingExcess

/-- The independent set inequality in the form needed after suppression. -/
theorem CriticalOn.crossing_strict (crit : CriticalOn G S) (asub : A ⊆ S) (bsub : B ⊆ S)
    (low : ∀ a ∈ A, degIn G S a = 4) (degree : ∀ b ∈ B, degIn G S b = 5)
    (ind : (∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) ∨ (∀ a ∈ B, ∀ b ∈ B, ¬ G.Adj a b))
    (pos : 0 < A.card + B.card) :
    crossing G A B < A.card + 2 * B.card := by
  by_contra! fail
  obtain ⟨U,ua,W,wb,m⟩ := CrossingExcess.minimum pos fail
  apply m.impossible crit (ua.trans asub) (wb.trans bsub) (fun _ hu => low _ (ua hu))
    (fun _ hw => degree _ (wb hw))
  exact ind.imp (fun h _ hu _ hv => h _ (ua hu) _ (ua hv))
    (fun h _ hu _ hv => h _ (wb hu) _ (wb hv))

theorem CriticalOn.crossing_bound (crit : CriticalOn G S) (asub : A ⊆ S) (bsub : B ⊆ S)
    (low : ∀ a ∈ A, degIn G S a = 4) (degree : ∀ b ∈ B, degIn G S b = 5)
    (ind : ∀ a ∈ A, ∀ a' ∈ A, ¬ G.Adj a a') :
    crossing G A B ≤ A.card + 3 * B.card := by
  rcases B.eq_empty_or_nonempty with rfl | ne
  · simp [crossing]
  have bound := crit.crossing_strict asub bsub low degree (.inl ind)
    (by have := card_pos.mpr ne; omega)
  omega

end BK9.V3
