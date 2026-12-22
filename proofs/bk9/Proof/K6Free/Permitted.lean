import K6Free.PathSwap

/-!
# Permitted departures (v3 note A-021, §2, last paragraphs) and the next mark (§3)

`CommonNbr`, `UniqueCommon` and `Permitted` are statements about the graph and the four-clique
only, so they can be compared between different states.

* `Optimal.exists_permitted_three`: among any three members of the mark one is permitted.
* `Optimal.exists_permitted_two`: with a unique common neighbour, among any two.
* `next_mark`: if `p` is permitted on the mark `Q` of one optimal state and
  `Q' = Q - p + z` (`z ≠ p`) is the mark of another optimal state, then `z` sees `p`, and `p` is
  the only common neighbour of `Q'`.
-/

open Finset

namespace BK9.K6Free

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `t` is a vertex of `U` outside `Q` adjacent to every member of `Q`. -/
def CommonNbr (G : SimpleGraph V) (U Q : Finset V) (t : V) : Prop :=
  t ∈ U ∧ t ∉ Q ∧ ∀ q ∈ Q, G.Adj t q

/-- `Q` has exactly one common neighbour. -/
def UniqueCommon (G : SimpleGraph V) (U Q : Finset V) : Prop :=
  ∃ t, CommonNbr G U Q t ∧ ∀ t', CommonNbr G U Q t' → t' = t

/-- The departure of `p` from `Q` is permitted: no witness against `p`, or the extra option. -/
def Permitted (G : SimpleGraph V) (U Q : Finset V) (p : V) : Prop :=
  p ∈ Q ∧ ((∀ u, ¬ Witness G U Q p u) ∨
    ∃ t q u v, CommonNbr G U Q t ∧ (∀ t', CommonNbr G U Q t' → t' = t) ∧ q ∈ Q ∧ q ≠ p ∧
      Witness G U Q p u ∧ Witness G U Q q v ∧ ¬ G.Adj u t)

variable [Fintype V] {U A R : Finset V} {y : V}

omit [DecidableEq V] [DecidableRel G.Adj] [Fintype V] in
theorem exists_witness_of_not_permitted {Q : Finset V} {p : V} (hp : p ∈ Q)
    (h : ¬ Permitted G U Q p) : ∃ u, Witness G U Q p u := by
  by_contra hno
  push Not at hno
  exact h ⟨hp, Or.inl hno⟩

/-- **A-021 §2.**  Among any three members of the mark, one is permitted. -/
theorem Optimal.exists_permitted_three (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9)
    (hK : G.CliqueFree 6) (ho : Optimal G U y A R) {X : Finset V} (hX : X ⊆ markSet G R y)
    (h3 : 3 ≤ X.card) : ∃ p ∈ X, Permitted G U (markSet G R y) p := by
  by_contra hno
  push Not at hno
  obtain ⟨p₁, p₂, p₃, h1, h2, h3, h12, h13, h23⟩ := two_lt_card_iff.mp h3
  obtain ⟨u₁, hu₁⟩ := exists_witness_of_not_permitted (hX h1) (hno p₁ h1)
  obtain ⟨u₂, hu₂⟩ := exists_witness_of_not_permitted (hX h2) (hno p₂ h2)
  obtain ⟨u₃, hu₃⟩ := exists_witness_of_not_permitted (hX h3) (hno p₃ h3)
  exact ho.witness_le_two hU hΔ hK (hX h1) (hX h2) (hX h3) hu₁ hu₂ hu₃
    (hu₁.ne_of_ne hu₂ (hX h1) h12) (hu₁.ne_of_ne hu₃ (hX h1) h13)
    (hu₂.ne_of_ne hu₃ (hX h2) h23)

/-- **A-021 §2.**  If the mark has a unique common neighbour, among any two members one is
permitted. -/
theorem Optimal.exists_permitted_two (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9)
    (hK : G.CliqueFree 6) (ho : Optimal G U y A R) (huc : UniqueCommon G U (markSet G R y))
    {X : Finset V} (hX : X ⊆ markSet G R y) (h2 : 2 ≤ X.card) :
    ∃ p ∈ X, Permitted G U (markSet G R y) p := by
  by_contra hno
  push Not at hno
  obtain ⟨p₁, p₂, h1, h2, h12⟩ := one_lt_card_iff.mp h2
  obtain ⟨u₁, hu₁⟩ := exists_witness_of_not_permitted (hX h1) (hno p₁ h1)
  obtain ⟨u₂, hu₂⟩ := exists_witness_of_not_permitted (hX h2) (hno p₂ h2)
  obtain ⟨t, ht, htu⟩ := huc
  have ha1 : G.Adj u₁ t := by
    by_contra hna
    exact hno p₁ h1 ⟨hX h1, Or.inr ⟨t, p₂, u₁, u₂, ht, htu, hX h2, h12.symm, hu₁, hu₂, hna⟩⟩
  have ha2 : G.Adj u₂ t := by
    by_contra hna
    exact hno p₂ h2 ⟨hX h2, Or.inr ⟨t, p₁, u₂, u₁, ht, htu, hX h1, h12, hu₂, hu₁, hna⟩⟩
  exact ho.common_not_both hU hΔ hK (hX h1) (hX h2) h12 hu₁ hu₂ ht.1 ht.2.1 ht.2.2 ⟨ha1, ha2⟩

theorem Optimal.exists_permitted (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9)
    (hK : G.CliqueFree 6) (ho : Optimal G U y A R) :
    ∃ p ∈ markSet G R y, Permitted G U (markSet G R y) p := by
  obtain ⟨hQ, -⟩ := ho.mark_clique hU hΔ hK
  exact ho.exists_permitted_three hU hΔ hK Subset.rfl (by rw [hQ.2]; norm_num)

omit [Fintype V] in
theorem Optimal.markSet_subset_univ (ho : Optimal G U y A R) : markSet G R y ⊆ U := by
  intro x hx
  rw [← ho.1.union_insert_right]
  exact mem_union_right _ (markSet_subset hx)

/-- **A-021 §3.**  Let `p` be permitted on the mark `Q` of an optimal state, and let
`Q' = Q - p + z` with `z ≠ p` be the mark of another optimal state.  Then `z` sees `p`, so
`Q ∪ {z}` is a five-clique, and `p` is the unique common neighbour of `Q'`. -/
theorem next_mark (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 6)
    {A' R' : Finset V} {z p : V} (ho : Optimal G U y A R) (ho' : Optimal G U z A' R')
    (hperm : Permitted G U (markSet G R y) p)
    (hQ' : markSet G R' z = insert z ((markSet G R y).erase p)) (hzp : z ≠ p) :
    G.Adj z p ∧ CommonNbr G U (markSet G R' z) p ∧
      ∀ t', CommonNbr G U (markSet G R' z) t' → t' = p := by
  obtain ⟨hQ, -⟩ := ho.mark_clique hU hΔ hK
  obtain ⟨hQc', -⟩ := ho'.mark_clique hU hΔ hK
  have hp : p ∈ markSet G R y := hperm.1
  have hzU : z ∈ U := ho'.1.1
  have hpU : p ∈ U := ho.markSet_subset_univ hp
  have hzQ : z ∉ markSet G R y := by
    intro hz
    have h1 : z ∈ (markSet G R y).erase p := mem_erase.mpr ⟨hzp, hz⟩
    have h2 := hQc'.2
    rw [hQ', insert_eq_of_mem h1, card_erase_of_mem hp, hQ.2] at h2
    omega
  have hsub : ∀ x ∈ markSet G R y, x ≠ p → x ∈ markSet G R' z := fun x hx hxp =>
    hQ' ▸ mem_insert_of_mem (mem_erase.mpr ⟨hxp, hx⟩)
  have hzadj : ∀ x ∈ markSet G R y, x ≠ p → G.Adj z x := fun x hx hxp =>
    hQc'.1 self_mem_markSet (hsub x hx hxp) (fun h => hzQ (h ▸ hx))
  have hpQ' : p ∉ markSet G R' z := by
    rw [hQ', mem_insert]
    rintro (h | h)
    · exact hzp h.symm
    · exact (mem_erase.mp h).1 rfl
  have hmemQ' : ∀ x ∈ markSet G R' z, x = z ∨ (x ∈ markSet G R y ∧ x ≠ p) := by
    intro x hx
    rw [hQ', mem_insert] at hx
    rcases hx with h | h
    · exact Or.inl h
    · exact Or.inr ⟨(mem_erase.mp h).2, (mem_erase.mp h).1⟩
  -- `z` sees `p`
  have hadj : G.Adj z p := by
    by_contra hnz
    have hzw : Witness G U (markSet G R y) p z := ⟨hzU, hzQ, hnz, hzadj⟩
    rcases hperm.2 with hno | ⟨t, q, u, v, ht, -, hq, hqp, hu, hv, hut⟩
    · exact hno z hzw
    · have hzu : z = u := by
        by_contra hne
        exact ho.witness_le_two hU hΔ hK hp hq hp hu hv hzw
          (hu.ne_of_ne hv hp hqp.symm) (Ne.symm hne) (hv.ne_of_ne hzw hq hqp)
      subst hzu
      have htz : t ≠ z := by
        rintro rfl
        exact hnz (ht.2.2 p hp)
      have hw1 : Witness G U (markSet G R' z) z p := by
        refine ⟨hpU, hpQ', fun h => hnz h.symm, fun x hx hxz => ?_⟩
        rcases hmemQ' x hx with h | ⟨h1, h2⟩
        · exact absurd h hxz
        · exact hQ.1 hp h1 (Ne.symm h2)
      have hw2 : Witness G U (markSet G R' z) z t := by
        refine ⟨ht.1, ?_, fun h => hut h.symm, fun x hx hxz => ?_⟩
        · intro h
          rcases hmemQ' t h with h' | ⟨h1, -⟩
          · exact htz h'
          · exact ht.2.1 h1
        · rcases hmemQ' x hx with h | ⟨h1, -⟩
          · exact absurd h hxz
          · exact ht.2.2 x h1
      have hpt : p ≠ t := fun h => ht.2.1 (h ▸ hp)
      have hqQ' : q ∈ markSet G R' z := hsub q hq hqp
      have hqz : q ≠ z := fun h => hzQ (h ▸ hq)
      obtain ⟨c, hc1, hc2⟩ := ho'.1.2.2.2.1
      obtain ⟨-, hnadj, -⟩ := ho'.witnesses_same hU hΔ hK self_mem_markSet self_mem_markSet
        hqQ' hqz hqz hw1 hw2 hpt hc1 hc2
      exact hnadj (ht.2.2 p hp).symm
  have hcomm : CommonNbr G U (markSet G R' z) p := by
    refine ⟨hpU, hpQ', fun x hx => ?_⟩
    rcases hmemQ' x hx with rfl | ⟨h1, h2⟩
    · exact hadj.symm
    · exact hQ.1 hp h1 (Ne.symm h2)
  refine ⟨hadj, hcomm, fun t' ht' => ?_⟩
  by_contra hne
  -- `t'` misses `p`, else a six-clique
  have hnadj : ¬ G.Adj t' p := by
    intro hadj'
    refine hK (insert t' (insert p (markSet G R' z))) ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [coe_insert, Set.mem_insert_iff, mem_coe] at ha hb
      rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb
      · exact absurd rfl hab
      · exact hadj'
      · exact ht'.2.2 b hb
      · exact hadj'.symm
      · exact absurd rfl hab
      · exact hcomm.2.2 b hb
      · exact (ht'.2.2 a ha).symm
      · exact (hcomm.2.2 a ha).symm
      · exact hQc'.1 ha hb hab
    · rw [card_insert_of_notMem, card_insert_of_notMem hpQ', hQc'.2]
      rw [mem_insert]
      rintro (h | h)
      · exact hne h
      · exact ht'.2.1 h
  have ht'Q : t' ∉ markSet G R y := by
    intro h
    exact ht'.2.1 (hsub t' h hne)
  have ht'w : Witness G U (markSet G R y) p t' :=
    ⟨ht'.1, ht'Q, hnadj, fun x hx hxp => ht'.2.2 x (hsub x hx hxp)⟩
  rcases hperm.2 with hno | ⟨t, q, u, v, ht, htuniq, hq, hqp, hu, hv, hut⟩
  · exact hno t' ht'w
  · have ht'u : t' = u := by
      by_contra hne'
      exact ho.witness_le_two hU hΔ hK hp hq hp hu hv ht'w
        (hu.ne_of_ne hv hp hqp.symm) (Ne.symm hne') (hv.ne_of_ne ht'w hq hqp)
    subst ht'u
    have hzt : z = t := htuniq z ⟨hzU, hzQ, fun x hx => by
      by_cases hxp : x = p
      · exact hxp ▸ hadj
      · exact hzadj x hx hxp⟩
    exact hut (hzt ▸ ht'.2.2 z self_mem_markSet)

end BK9.K6Free
