import K6Free.Marks

/-!
# Witnesses (v3 note A-021, §2, first paragraph)

At an optimal state `(y, A, R)` with mark `Q`, a *witness against* `p ∈ Q` is a vertex outside `Q`
adjacent to every member of `Q` except `p`.

* `Optimal.witness_mem`: a witness lies in `A`.
* `Optimal.witness_repeats`: in every 5-colouring of `A`, a witness never supplies its colour
  uniquely to a member of `Q`.  This is the degree count `4 + 3 + 3 > 9` of the note.
-/

open Finset

namespace BK9.K6Free

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Greedy extension: vertices with fewer than `k` neighbours in `S ∪ D` can all be added. -/
theorem colOn_union_of_degIn_lt {S : Finset V} {k : ℕ} (hS : ColOn G S k) :
    ∀ D : Finset V, (∀ v ∈ D, degIn G (S ∪ D) v < k) → ColOn G (S ∪ D) k := by
  intro D
  induction D using Finset.induction_on with
  | empty =>
    intro _
    rw [union_empty]
    exact hS
  | insert a D _ ih =>
    intro hD
    have ih' : ColOn G (S ∪ D) k := ih fun v hv =>
      lt_of_le_of_lt (degIn_mono (union_subset_union_right (subset_insert a D)) v)
        (hD v (mem_insert_of_mem hv))
    refine colOn_of_degIn_lt (v := a) (ih'.mono ?_) (hD a (mem_insert_self a D))
    intro x hx
    obtain ⟨hxa, hx⟩ := mem_erase.mp hx
    rcases mem_union.mp hx with h | h
    · exact mem_union_left _ h
    · exact mem_union_right _ ((mem_insert.mp h).resolve_left hxa)

/-- `u` is a witness against `p` on the four-clique `Q`. -/
def Witness (G : SimpleGraph V) (U Q : Finset V) (p u : V) : Prop :=
  u ∈ U ∧ u ∉ Q ∧ ¬ G.Adj u p ∧ ∀ z ∈ Q, z ≠ p → G.Adj u z

variable [Fintype V] {U A R : Finset V} {y : V}

/-- A witness lies in `A`. -/
theorem Optimal.witness_mem (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 6)
    (ho : Optimal G U y A R) {p z u : V} (hz : z ∈ markSet G R y) (hzp : z ≠ p)
    (hu : Witness G U (markSet G R y) p u) : u ∈ A := by
  obtain ⟨huU, huQ, -, hadj⟩ := hu
  rw [← ho.1.union_insert_right] at huU
  rcases mem_union.mp huU with h | h
  · exact h
  · exact absurd (ho.mark_closed hU hΔ hK hz h (hadj z hz hzp).symm) huQ

/-- **A-021 §2, first paragraph.**  In a 5-colouring of `A`, a witness `u` against `p` does not
supply its colour uniquely to any `z ∈ Q - p`: some other neighbour of `z` in `A` has the colour
of `u`. -/
theorem Optimal.witness_repeats (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9)
    (hK : G.CliqueFree 6) (ho : Optimal G U y A R) {p z u : V} (hp : p ∈ markSet G R y)
    (hz : z ∈ markSet G R y) (hzp : z ≠ p) (hu : Witness G U (markSet G R y) p u)
    {c : V → ℕ} (hc1 : ∀ x ∈ A, c x < 5) (hc2 : ∀ x ∈ A, ∀ w ∈ A, G.Adj x w → c x ≠ c w) :
    ∃ w ∈ anchors G A z, w ≠ u ∧ c w = c u := by
  by_contra huniq
  push Not at huniq
  have huA : u ∈ A := ho.witness_mem hU hΔ hK hz hzp hu
  obtain ⟨-, huQ, hup, hadj⟩ := hu
  obtain ⟨hQ, -⟩ := ho.mark_clique hU hΔ hK
  have hf := ho.1
  have hyA : y ∉ A := hf.notMem_left
  have hdis : Disjoint A R := hf.2.2.1
  have hQJ : markSet G R y ⊆ insert y R := markSet_subset
  -- `A` misses the mark
  have hAQ : ∀ x ∈ A, x ∉ markSet G R y := by
    intro x hxA hxQ
    rcases mem_insert.mp (hQJ hxQ) with rfl | h
    · exact hyA hxA
    · exact disjoint_left.mp hdis hxA h
  have hzA : z ∉ A := fun h => hAQ z h hz
  -- (a) at least four neighbours in `A`
  have h4 : 4 ≤ degIn G A u := by
    by_contra hlt
    have hcard : (insert (c u) ((anchors G A u).image c)).card < (range 5).card := by
      rw [card_range]
      have h1 : ((anchors G A u).image c).card ≤ degIn G A u := card_image_le
      have h2 := card_insert_le (c u) ((anchors G A u).image c)
      omega
    obtain ⟨a, ha, hna⟩ := exists_notMem_of_card hcard
    have hacu : a ≠ c u := fun h => hna (h ▸ mem_insert_self _ _)
    have hanb : ∀ w ∈ anchors G A u, c w ≠ a := fun w hw h =>
      hna (mem_insert_of_mem (mem_image.mpr ⟨w, hw, h⟩))
    refine ho.mark_not_colOn hU hΔ hK hz
      (colOn_of_free (v := z) (c := Function.update c u a) (a := c u) ?_ ?_ (hc1 u huA) ?_)
    · intro x hx
      have hxA : x ∈ A := (mem_insert.mp (mem_erase.mp hx).2).resolve_left (mem_erase.mp hx).1
      by_cases h : x = u
      · subst h
        rw [Function.update_self]
        exact mem_range.mp ha
      · rw [Function.update_of_ne h]
        exact hc1 x hxA
    · intro x hx w hw hxw
      have hxA : x ∈ A := (mem_insert.mp (mem_erase.mp hx).2).resolve_left (mem_erase.mp hx).1
      have hwA : w ∈ A := (mem_insert.mp (mem_erase.mp hw).2).resolve_left (mem_erase.mp hw).1
      by_cases h1 : x = u
      · subst h1
        have h2 : w ≠ x := (G.ne_of_adj hxw).symm
        rw [Function.update_self, Function.update_of_ne h2]
        exact (hanb w (mem_anchors.mpr ⟨hwA, hxw⟩)).symm
      · by_cases h2 : w = u
        · subst h2
          rw [Function.update_self, Function.update_of_ne h1]
          exact hanb x (mem_anchors.mpr ⟨hxA, hxw.symm⟩)
        · rw [Function.update_of_ne h1, Function.update_of_ne h2]
          exact hc2 x hxA w hwA hxw
    · intro w hw
      obtain ⟨hwJ, hzw⟩ := mem_anchors.mp hw
      have hwA : w ∈ A := (mem_insert.mp hwJ).resolve_left (G.ne_of_adj hzw).symm
      by_cases h : w = u
      · subst h
        rw [Function.update_self]
        exact hacu
      · rw [Function.update_of_ne h]
        exact huniq w (mem_anchors.mpr ⟨hwA, hzw⟩) h
  -- (b) at least three neighbours in `T = R - Q`
  have h3 : 3 ≤ degIn G (R \ markSet G R y) u := by
    by_contra hlt
    set Q := markSet G R y with hQdef
    set T := R \ Q with hTdef
    have hTR : T ⊆ R := sdiff_subset
    have hpz : p ∈ Q.erase z := mem_erase.mpr ⟨hzp.symm, hp⟩
    set D := (Q.erase z).erase p with hDdef
    have hDcard : D.card = 2 := by
      rw [hDdef, card_erase_of_mem hpz, card_erase_of_mem hz, hQ.2]
    have hDQ : ∀ x ∈ D, x ∈ Q := fun x hx => (mem_erase.mp (mem_erase.mp hx).2).2
    -- no edge from the mark to `T`
    have hQT : ∀ q ∈ Q, ∀ x ∈ T, ¬ G.Adj q x := fun q hq x hx hqx =>
      (mem_sdiff.mp hx).2 (ho.mark_closed hU hΔ hK hq (mem_insert_of_mem (hTR hx)) hqx)
    have huT : u ∉ T := fun h => disjoint_left.mp hdis huA (hTR h)
    -- the three-colour side
    have hR1 : ColOn G (insert u T) 3 := by
      refine colOn_of_degIn_lt (v := u) ?_ ?_
      · rw [erase_insert huT]
        exact hf.2.2.2.2.mono hTR
      · rw [degIn_insert_self]
        exact not_le.mp hlt
    have hR2 : ColOn G (insert u T ∪ D) 3 := by
      refine colOn_union_of_degIn_lt hR1 D fun v hv => ?_
      have hsub : anchors G (insert u T ∪ D) v ⊆ insert u (D.erase v) := by
        intro x hx
        obtain ⟨hxm, hvx⟩ := mem_anchors.mp hx
        rcases mem_union.mp hxm with h | h
        · rcases mem_insert.mp h with rfl | h
          · exact mem_insert_self _ _
          · exact absurd hvx (hQT v (hDQ v hv) x h)
        · exact mem_insert_of_mem (mem_erase.mpr ⟨(G.ne_of_adj hvx).symm, h⟩)
      have h1 := card_le_card hsub
      have h2 := card_insert_le u (D.erase v)
      have h3 : (D.erase v).card = 1 := by rw [card_erase_of_mem hv, hDcard]
      unfold degIn
      omega
    have hR3 : ColOn G (insert u T ∪ D ∪ {p}) 3 := by
      refine colOn_union_of_degIn_lt hR2 {p} fun v hv => ?_
      rw [mem_singleton] at hv
      subst hv
      have hsub : anchors G (insert u T ∪ D ∪ {v}) v ⊆ D := by
        intro x hx
        obtain ⟨hxm, hvx⟩ := mem_anchors.mp hx
        rcases mem_union.mp hxm with h | h
        · rcases mem_union.mp h with h | h
          · rcases mem_insert.mp h with rfl | h
            · exact absurd hvx.symm hup
            · exact absurd hvx (hQT v hp x h)
          · exact h
        · exact absurd (mem_singleton.mp h) (G.ne_of_adj hvx).symm
      have h1 := card_le_card hsub
      unfold degIn
      omega
    -- the five-colour side
    have hA' : ColOn G (insert z (A.erase u)) 5 := by
      refine colOn_of_free (v := z) (c := c) (a := c u) ?_ ?_ (hc1 u huA) ?_
      · intro x hx
        have := (mem_insert.mp (mem_erase.mp hx).2).resolve_left (mem_erase.mp hx).1
        exact hc1 x (mem_erase.mp this).2
      · intro x hx w hw hxw
        have h1 := (mem_insert.mp (mem_erase.mp hx).2).resolve_left (mem_erase.mp hx).1
        have h2 := (mem_insert.mp (mem_erase.mp hw).2).resolve_left (mem_erase.mp hw).1
        exact hc2 x (mem_erase.mp h1).2 w (mem_erase.mp h2).2 hxw
      · intro w hw
        obtain ⟨hwJ, hzw⟩ := mem_anchors.mp hw
        have h1 := (mem_insert.mp hwJ).resolve_left (G.ne_of_adj hzw).symm
        exact huniq w (mem_anchors.mpr ⟨(mem_erase.mp h1).2, hzw⟩) (mem_erase.mp h1).1
    -- together they colour `U`
    refine hU.1 ((colOn_union_add hA' hR3).mono ?_)
    intro x hx
    rw [← hf.union_insert_right] at hx
    rcases mem_union.mp hx with hxA | hxR
    · by_cases h : x = u
      · subst h
        exact mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_insert_self _ _)))
      · exact mem_union_left _ (mem_insert_of_mem (mem_erase.mpr ⟨h, hxA⟩))
    · by_cases hxQ : x ∈ Q
      · by_cases h1 : x = z
        · subst h1
          exact mem_union_left _ (mem_insert_self _ _)
        · by_cases h2 : x = p
          · subst h2
            exact mem_union_right _ (mem_union_right _ (mem_singleton_self _))
          · exact mem_union_right _ (mem_union_left _ (mem_union_right _
              (mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hxQ⟩⟩)))
      · have hxR' : x ∈ R := by
          rcases mem_insert.mp hxR with rfl | h
          · exact absurd self_mem_markSet hxQ
          · exact h
        exact mem_union_right _ (mem_union_left _ (mem_union_left _
          (mem_insert_of_mem (mem_sdiff.mpr ⟨hxR', hxQ⟩))))
  -- (c) three neighbours on the mark, and the count
  have hQ3 : 3 ≤ degIn G (markSet G R y) u := by
    have hsub : (markSet G R y).erase p ⊆ anchors G (markSet G R y) u := by
      intro x hx
      obtain ⟨hxp, hxQ⟩ := mem_erase.mp hx
      exact mem_anchors.mpr ⟨hxQ, hadj x hxQ hxp⟩
    have := card_le_card hsub
    rw [card_erase_of_mem hp, hQ.2] at this
    exact this
  have hd1 : Disjoint A (R \ markSet G R y) :=
    disjoint_left.mpr fun x hxA hxT => disjoint_left.mp hdis hxA (mem_sdiff.mp hxT).1
  have hd2 : Disjoint (A ∪ (R \ markSet G R y)) (markSet G R y) := by
    rw [disjoint_left]
    intro x hx hxQ
    rcases mem_union.mp hx with h | h
    · exact hAQ x h hxQ
    · exact (mem_sdiff.mp h).2 hxQ
  have hsum := degIn_le_degree (G := G) (A ∪ (R \ markSet G R y) ∪ markSet G R y) u
  rw [degIn_union hd2, degIn_union hd1] at hsum
  have := hΔ u
  omega

end BK9.K6Free
