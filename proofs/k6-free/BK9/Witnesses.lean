import BK9.Partition

/-!
# Witnesses

At an optimal state `(y, A, R)` with mark `Q`, a *witness against* `p ∈ Q` is a vertex outside `Q`
adjacent to every member of `Q` except `p`.

* `Optimal.witness_mem`: a witness lies in `A`.
* `Optimal.witness_repeats`: in every 5-colouring of `A`, a witness never supplies its colour
  uniquely to a member of `Q`.  This is the degree count `4 + 3 + 3 > 9` of the proof.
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

/-- In a 5-colouring of `A`, a witness `u` against `p` does not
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

/-!
# Repeated colours at the mark, and at most two witnesses

In a 5-colouring of `A`, a member `q` of the mark has six neighbours in `A` showing all five
colours, so exactly one colour is repeated, on exactly two neighbours.

* `repeat_unique`: the combinatorial fact, for `k + 1` vertices showing `k` colours.
* `Optimal.image_mark`: all five colours occur at each member of the mark.
* `Optimal.witnesses_same`: two distinct witnesses with a common neighbour `z` on the mark have
  the same colour, are non-adjacent, and are the only repeated neighbours of `z`.
* `Optimal.witness_le_two`: there are no three distinct witnesses.
-/

open Finset

namespace BK9.K6Free

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
/-- If `k + 1` vertices show exactly `k` colours, then any two distinct vertices whose colour is
repeated share that colour, and no third vertex has a repeated colour. -/
theorem repeat_unique {N : Finset V} {c : V → ℕ} {k : ℕ} (hcard : N.card = k + 1)
    (himg : N.image c = range k) {u v : V} (hu : u ∈ N) (hv : v ∈ N) (huv : u ≠ v)
    (hu' : ∃ w ∈ N, w ≠ u ∧ c w = c u) (hv' : ∃ w ∈ N, w ≠ v ∧ c w = c v) :
    c u = c v ∧ ∀ w ∈ N, (∃ x ∈ N, x ≠ w ∧ c x = c w) → w = u ∨ w = v := by
  obtain ⟨u', hu'N, hu'u, hu'c⟩ := hu'
  have himg' : (N.erase u).image c = range k := by
    apply Subset.antisymm
    · rw [← himg]
      exact image_subset_image (erase_subset u N)
    · intro a ha
      rw [← himg] at ha
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
      by_cases h : x = u
      · subst h
        exact mem_image.mpr ⟨u', mem_erase.mpr ⟨hu'u, hu'N⟩, hu'c⟩
      · exact mem_image.mpr ⟨x, mem_erase.mpr ⟨h, hx⟩, rfl⟩
  have hinj : Set.InjOn c (N.erase u) := by
    apply card_image_iff.mp
    rw [himg', card_range, card_erase_of_mem hu, hcard]
    rfl
  have key : ∀ w ∈ N, w ≠ u → (∃ x ∈ N, x ≠ w ∧ c x = c w) → c w = c u := by
    intro w hw hwu ⟨x, hx, hxw, hxc⟩
    by_cases h : x = u
    · subst h
      exact hxc.symm
    · exact absurd (hinj (mem_erase.mpr ⟨h, hx⟩) (mem_erase.mpr ⟨hwu, hw⟩) hxc) hxw
  have hvu : c v = c u := key v hv huv.symm hv'
  refine ⟨hvu.symm, fun w hw hw' => ?_⟩
  by_cases hwu : w = u
  · exact Or.inl hwu
  · right
    have hwc : c w = c u := key w hw hwu hw'
    exact hinj (mem_erase.mpr ⟨hwu, hw⟩) (mem_erase.mpr ⟨huv.symm, hv⟩) (hwc.trans hvu.symm)

theorem anchors_insert_self {S : Finset V} {v : V} : anchors G (insert v S) v = anchors G S v := by
  unfold anchors
  rw [filter_insert]
  simp

/-- If `J` is not `k`-colourable, every `k`-colouring of `J - v` shows all `k` colours on the
neighbours of `v`. -/
theorem image_anchors_eq_range {J : Finset V} {k : ℕ} {v : V} (hJ : ¬ ColOn G J k)
    {c : V → ℕ} (hc1 : ∀ x ∈ J.erase v, c x < k)
    (hc2 : ∀ x ∈ J.erase v, ∀ y ∈ J.erase v, G.Adj x y → c x ≠ c y) :
    (anchors G J v).image c = range k := by
  have hsub : (anchors G J v).image c ⊆ range k := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (hc1 x (mem_erase_of_mem_anchors hx))
  by_contra hne
  have hlt : ((anchors G J v).image c).card < (range k).card :=
    card_lt_card (ssubset_of_subset_of_ne hsub hne)
  obtain ⟨a, ha, hna⟩ := exists_notMem_of_card hlt
  exact hJ (colOn_of_free hc1 hc2 (mem_range.mp ha)
    (fun x hx h => hna (mem_image.mpr ⟨x, hx, h⟩)))

variable [Fintype V] {U A R : Finset V} {y : V}

/-- All five colours occur on the six neighbours in `A` of each member of the mark. -/
theorem Optimal.image_mark (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 6)
    (ho : Optimal G U y A R) {q : V} (hq : q ∈ markSet G R y) {c : V → ℕ}
    (hc1 : ∀ x ∈ A, c x < 5) (hc2 : ∀ x ∈ A, ∀ w ∈ A, G.Adj x w → c x ≠ c w) :
    (anchors G A q).image c = range 5 := by
  have hqA : q ∉ A := (ho.move_in_mark hU hΔ hK hq).1.notMem_left
  have := image_anchors_eq_range (G := G) (J := insert q A) (v := q) (c := c)
    (ho.mark_not_colOn hU hΔ hK hq)
    (by rw [erase_insert hqA]; exact hc1) (by rw [erase_insert hqA]; exact hc2)
  rwa [anchors_insert_self] at this

/-- **§2.2.**  Two distinct witnesses with a common neighbour `z` on the mark have the same
colour in every 5-colouring of `A`, and they are the only neighbours of `z` in `A` whose colour
is repeated at `z`. -/
theorem Optimal.witnesses_same (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9)
    (hK : G.CliqueFree 6) (ho : Optimal G U y A R) {p p' z u v : V}
    (hp : p ∈ markSet G R y) (hp' : p' ∈ markSet G R y) (hz : z ∈ markSet G R y)
    (hzp : z ≠ p) (hzp' : z ≠ p') (hu : Witness G U (markSet G R y) p u)
    (hv : Witness G U (markSet G R y) p' v) (huv : u ≠ v) {c : V → ℕ}
    (hc1 : ∀ x ∈ A, c x < 5) (hc2 : ∀ x ∈ A, ∀ w ∈ A, G.Adj x w → c x ≠ c w) :
    c u = c v ∧ ¬ G.Adj u v ∧
      ∀ w ∈ anchors G A z, (∃ x ∈ anchors G A z, x ≠ w ∧ c x = c w) → w = u ∨ w = v := by
  have huA := ho.witness_mem hU hΔ hK hz hzp hu
  have hvA := ho.witness_mem hU hΔ hK hz hzp' hv
  have huN : u ∈ anchors G A z := mem_anchors.mpr ⟨huA, (hu.2.2.2 z hz hzp).symm⟩
  have hvN : v ∈ anchors G A z := mem_anchors.mpr ⟨hvA, (hv.2.2.2 z hz hzp').symm⟩
  have hru := ho.witness_repeats hU hΔ hK hp hz hzp hu hc1 hc2
  have hrv := ho.witness_repeats hU hΔ hK hp' hz hzp' hv hc1 hc2
  obtain ⟨h1, h2⟩ := repeat_unique (N := anchors G A z) (c := c) (k := 5)
    (ho.mark_six hU hΔ hK hz) (ho.image_mark hU hΔ hK hz hc1 hc2) huN hvN huv hru hrv
  exact ⟨h1, fun hadj => hc2 u huA v hvA hadj h1, h2⟩

/-- **§2.2.**  There are no three distinct witnesses on one mark. -/
theorem Optimal.witness_le_two (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9)
    (hK : G.CliqueFree 6) (ho : Optimal G U y A R) {p₁ p₂ p₃ u₁ u₂ u₃ : V}
    (hp₁ : p₁ ∈ markSet G R y) (hp₂ : p₂ ∈ markSet G R y) (hp₃ : p₃ ∈ markSet G R y)
    (h₁ : Witness G U (markSet G R y) p₁ u₁) (h₂ : Witness G U (markSet G R y) p₂ u₂)
    (h₃ : Witness G U (markSet G R y) p₃ u₃) (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃) :
    False := by
  obtain ⟨hQ, -⟩ := ho.mark_clique hU hΔ hK
  -- a member of the mark other than the three targets
  have hcard : (({p₁, p₂, p₃} : Finset V)).card < (markSet G R y).card := by
    rw [hQ.2]
    exact lt_of_le_of_lt (card_le_three) (by norm_num)
  obtain ⟨z, hz, hzn⟩ := exists_mem_notMem_of_card_lt_card hcard
  have hz1 : z ≠ p₁ := fun h => hzn (by simp [h])
  have hz2 : z ≠ p₂ := fun h => hzn (by simp [h])
  have hz3 : z ≠ p₃ := fun h => hzn (by simp [h])
  obtain ⟨c, hc1, hc2⟩ := ho.1.2.2.2.1
  obtain ⟨-, -, honly⟩ := ho.witnesses_same hU hΔ hK hp₁ hp₂ hz hz1 hz2 h₁ h₂ h12 hc1 hc2
  have hu3A := ho.witness_mem hU hΔ hK hz hz3 h₃
  have hu3N : u₃ ∈ anchors G A z := mem_anchors.mpr ⟨hu3A, (h₃.2.2.2 z hz hz3).symm⟩
  have hr3 := ho.witness_repeats hU hΔ hK hp₃ hz hz3 h₃ hc1 hc2
  obtain ⟨w, hw, hwu, hwc⟩ := hr3
  rcases honly u₃ hu3N ⟨w, hw, hwu, hwc⟩ with h | h
  · exact h13 h.symm
  · exact h23 h.symm

end BK9.K6Free

/-!
# Two witnesses against distinct members of the mark

`u` is a witness against `p`, `v` against `q`, with `p ≠ q`.

* `update_proper`: recolouring one vertex with a colour its neighbours do not use.
* `Optimal.two_witness_four`: `u` has at least four neighbours in `A`.
-/

open Finset

namespace BK9.K6Free

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Recolouring `u` with a colour not used on its neighbours in `A` keeps a proper colouring. -/
theorem update_proper {A : Finset V} {c : V → ℕ} {k : ℕ} {u : V} {a : ℕ}
    (hc1 : ∀ x ∈ A, c x < k) (hc2 : ∀ x ∈ A, ∀ w ∈ A, G.Adj x w → c x ≠ c w) (ha : a < k)
    (hfree : ∀ w ∈ anchors G A u, c w ≠ a) :
    (∀ x ∈ A, Function.update c u a x < k) ∧
      ∀ x ∈ A, ∀ w ∈ A, G.Adj x w → Function.update c u a x ≠ Function.update c u a w := by
  refine ⟨fun x hx => ?_, fun x hx w hw hxw => ?_⟩
  · by_cases h : x = u
    · subst h
      rw [Function.update_self]
      exact ha
    · rw [Function.update_of_ne h]
      exact hc1 x hx
  · by_cases h1 : x = u
    · subst h1
      have h2 : w ≠ x := (G.ne_of_adj hxw).symm
      rw [Function.update_self, Function.update_of_ne h2]
      exact (hfree w (mem_anchors.mpr ⟨hw, hxw⟩)).symm
    · by_cases h2 : w = u
      · subst h2
        rw [Function.update_self, Function.update_of_ne h1]
        exact hfree x (mem_anchors.mpr ⟨hx, hxw.symm⟩)
      · rw [Function.update_of_ne h1, Function.update_of_ne h2]
        exact hc2 x hx w hw hxw

/-- Extending a colouring to one more vertex with a prescribed free colour, keeping the old
values. -/
theorem extend_colouring {S : Finset V} {e : V → ℕ} {k : ℕ} {x : V} {a : ℕ} (hx : x ∉ S)
    (he1 : ∀ w ∈ S, e w < k) (he2 : ∀ w ∈ S, ∀ w' ∈ S, G.Adj w w' → e w ≠ e w') (ha : a < k)
    (hfree : ∀ w ∈ anchors G S x, e w ≠ a) :
    ∃ e' : V → ℕ, (∀ w ∈ insert x S, e' w < k) ∧
      (∀ w ∈ insert x S, ∀ w' ∈ insert x S, G.Adj w w' → e' w ≠ e' w') ∧ e' x = a ∧
      ∀ w ∈ S, e' w = e w := by
  have hne : ∀ w ∈ S, w ≠ x := fun w hw h => hx (h ▸ hw)
  refine ⟨Function.update e x a, ?_, ?_, Function.update_self .., fun w hw =>
    Function.update_of_ne (hne w hw) ..⟩
  · intro w hw
    rcases mem_insert.mp hw with rfl | h
    · rw [Function.update_self]
      exact ha
    · rw [Function.update_of_ne (hne w h)]
      exact he1 w h
  · intro w hw w' hw' hadj
    rcases mem_insert.mp hw with rfl | h <;> rcases mem_insert.mp hw' with rfl | h'
    · exact absurd hadj G.irrefl
    · rw [Function.update_self, Function.update_of_ne (hne w' h')]
      exact (hfree w' (mem_anchors.mpr ⟨h', hadj⟩)).symm
    · rw [Function.update_self, Function.update_of_ne (hne w h)]
      exact hfree w (mem_anchors.mpr ⟨h, hadj.symm⟩)
    · rw [Function.update_of_ne (hne w h), Function.update_of_ne (hne w' h')]
      exact he2 w h w' h' hadj

variable [Fintype V] {U A R : Finset V} {y : V}

/-- A member of the mark other than two given ones. -/
theorem Optimal.exists_third (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 6)
    (ho : Optimal G U y A R) (p q : V) :
    ∃ z ∈ markSet G R y, z ≠ p ∧ z ≠ q := by
  obtain ⟨hQ, -⟩ := ho.mark_clique hU hΔ hK
  have hcard : (({p, q} : Finset V)).card < (markSet G R y).card := by
    rw [hQ.2]
    exact lt_of_le_of_lt card_le_two (by norm_num)
  obtain ⟨z, hz, hzn⟩ := exists_mem_notMem_of_card_lt_card hcard
  exact ⟨z, hz, fun h => hzn (by simp [h]), fun h => hzn (by simp [h])⟩

omit [DecidableEq V] [DecidableRel G.Adj] [Fintype V] in
/-- Witnesses against distinct members are distinct. -/
theorem Witness.ne_of_ne {U Q : Finset V} {p q u v : V} (hu : Witness G U Q p u)
    (hv : Witness G U Q q v) (hp : p ∈ Q) (hpq : p ≠ q) : u ≠ v := by
  rintro rfl
  exact hu.2.2.1 (hv.2.2.2 p hp hpq)

/-- **§2.2.**  With witnesses against two distinct members, each witness has at least four
neighbours in `A`: otherwise it could change colour alone. -/
theorem Optimal.two_witness_four (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9)
    (hK : G.CliqueFree 6) (ho : Optimal G U y A R) {p q u v : V}
    (hp : p ∈ markSet G R y) (hq : q ∈ markSet G R y) (hpq : p ≠ q)
    (hu : Witness G U (markSet G R y) p u) (hv : Witness G U (markSet G R y) q v) :
    4 ≤ degIn G A u := by
  by_contra hlt
  obtain ⟨z, hz, hzp, hzq⟩ := ho.exists_third hU hΔ hK p q
  have huv := hu.ne_of_ne hv hp hpq
  obtain ⟨c, hc1, hc2⟩ := ho.1.2.2.2.1
  obtain ⟨hsame, -, -⟩ := ho.witnesses_same hU hΔ hK hp hq hz hzp hzq hu hv huv hc1 hc2
  have hcard : (insert (c u) ((anchors G A u).image c)).card < (range 5).card := by
    rw [card_range]
    have h1 : ((anchors G A u).image c).card ≤ degIn G A u := card_image_le
    have h2 := card_insert_le (c u) ((anchors G A u).image c)
    omega
  obtain ⟨a, ha, hna⟩ := exists_notMem_of_card hcard
  have hacu : a ≠ c u := fun h => hna (h ▸ mem_insert_self _ _)
  obtain ⟨h1, h2⟩ := update_proper (u := u) hc1 hc2 (mem_range.mp ha) fun w hw h =>
    hna (mem_insert_of_mem (mem_image.mpr ⟨w, hw, h⟩))
  obtain ⟨hsame', -, -⟩ := ho.witnesses_same hU hΔ hK hp hq hz hzp hzq hu hv huv h1 h2
  rw [Function.update_self, Function.update_of_ne huv.symm] at hsame'
  exact hacu (hsame'.trans hsame.symm)

/-- A witness has three neighbours on the mark, so its neighbours in `A` and in `T = R - Q`
number at most six. -/
theorem Optimal.witness_sum (hΔ : ∀ v, G.degree v ≤ 9) (ho : Optimal G U y A R) {p u : V}
    (hp : p ∈ markSet G R y) (hcard : (markSet G R y).card = 4)
    (hu : Witness G U (markSet G R y) p u) :
    degIn G A u + degIn G (R \ markSet G R y) u ≤ 6 := by
  have hf := ho.1
  have hQ3 : 3 ≤ degIn G (markSet G R y) u := by
    have hsub : (markSet G R y).erase p ⊆ anchors G (markSet G R y) u := by
      intro x hx
      obtain ⟨hxp, hxQ⟩ := mem_erase.mp hx
      exact mem_anchors.mpr ⟨hxQ, hu.2.2.2 x hxQ hxp⟩
    have := card_le_card hsub
    rw [card_erase_of_mem hp, hcard] at this
    exact this
  have hd1 : Disjoint A (R \ markSet G R y) :=
    disjoint_left.mpr fun x hxA hxT => disjoint_left.mp hf.2.2.1 hxA (mem_sdiff.mp hxT).1
  have hd2 : Disjoint (A ∪ (R \ markSet G R y)) (markSet G R y) := by
    rw [disjoint_left]
    intro x hx hxQ
    rcases mem_union.mp hx with h | h
    · rcases mem_insert.mp (markSet_subset hxQ) with rfl | h'
      · exact hf.notMem_left h
      · exact disjoint_left.mp hf.2.2.1 h h'
    · exact (mem_sdiff.mp h).2 hxQ
  have hsum := degIn_le_degree (G := G) (A ∪ (R \ markSet G R y) ∪ markSet G R y) u
  rw [degIn_union hd2, degIn_union hd1] at hsum
  have := hΔ u
  omega

/-- **§2.2.**  With witnesses `u` against `p` and `v` against `q ≠ p`, the witness `v` has at
least two neighbours in `T = R - Q`.  Otherwise 3-colour `T`, give `u, p` one colour, `v, q`
another and a third member of `Q` the last; the fourth member takes the colour freed in `A`. -/
theorem Optimal.two_witness_T (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9)
    (hK : G.CliqueFree 6) (ho : Optimal G U y A R) {p q u v : V}
    (hp : p ∈ markSet G R y) (hq : q ∈ markSet G R y) (hpq : p ≠ q)
    (hu : Witness G U (markSet G R y) p u) (hv : Witness G U (markSet G R y) q v) :
    2 ≤ degIn G (R \ markSet G R y) v := by
  by_contra hlt
  obtain ⟨hQ, -⟩ := ho.mark_clique hU hΔ hK
  have hf := ho.1
  have hdis : Disjoint A R := hf.2.2.1
  have huv := hu.ne_of_ne hv hp hpq
  have hu4 := ho.two_witness_four hU hΔ hK hp hq hpq hu hv
  have hus := ho.witness_sum hΔ hp hQ.2 hu
  set Q := markSet G R y with hQdef
  set T := R \ Q with hTdef
  have hTR : T ⊆ R := sdiff_subset
  -- the two remaining members of the mark
  have hqp : q ∈ Q.erase p := mem_erase.mpr ⟨hpq.symm, hq⟩
  have hDcard : ((Q.erase p).erase q).card = 2 := by
    rw [card_erase_of_mem hqp, card_erase_of_mem hp, hQ.2]
  obtain ⟨z₁, z₂, hz12, hD⟩ := card_eq_two.mp hDcard
  have hmemD : ∀ x, x ∈ Q → x ≠ p → x ≠ q → x = z₁ ∨ x = z₂ := by
    intro x hxQ hxp hxq
    have : x ∈ ({z₁, z₂} : Finset V) := hD ▸ mem_erase.mpr ⟨hxq, mem_erase.mpr ⟨hxp, hxQ⟩⟩
    rcases mem_insert.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (mem_singleton.mp h)
  have hz1D : z₁ ∈ (Q.erase p).erase q := hD ▸ mem_insert_self _ _
  have hz2D : z₂ ∈ (Q.erase p).erase q := hD ▸ mem_insert_of_mem (mem_singleton_self _)
  have hz1q := (mem_erase.mp hz1D).1
  have hz1p := (mem_erase.mp (mem_erase.mp hz1D).2).1
  have hz1Q := (mem_erase.mp (mem_erase.mp hz1D).2).2
  have hz2q := (mem_erase.mp hz2D).1
  have hz2p := (mem_erase.mp (mem_erase.mp hz2D).2).1
  have hz2Q := (mem_erase.mp (mem_erase.mp hz2D).2).2
  have huA := ho.witness_mem hU hΔ hK hz1Q hz1p hu
  have hvA := ho.witness_mem hU hΔ hK hz1Q hz1q hv
  -- colourings of the two sides
  obtain ⟨c, hc1, hc2⟩ := hf.2.2.2.1
  obtain ⟨d, hd1, hd2⟩ := hf.2.2.2.2
  obtain ⟨hsame, hnadj, honly⟩ :=
    ho.witnesses_same hU hΔ hK hp hq hz2Q hz2p hz2q hu hv huv hc1 hc2
  -- basic non-memberships
  have hAQ : ∀ x ∈ A, x ∉ Q := by
    intro x hxA hxQ
    rcases mem_insert.mp (markSet_subset hxQ) with rfl | h
    · exact hf.notMem_left hxA
    · exact disjoint_left.mp hdis hxA h
  have hAT : ∀ x ∈ A, x ∉ T := fun x hxA hxT => disjoint_left.mp hdis hxA (hTR hxT)
  have hQT : ∀ x ∈ Q, x ∉ T := fun x hxQ hxT => (mem_sdiff.mp hxT).2 hxQ
  have hnoQT : ∀ x ∈ Q, ∀ w ∈ T, ¬ G.Adj x w := fun x hx w hw hxw =>
    (mem_sdiff.mp hw).2 (ho.mark_closed hU hΔ hK hx (mem_insert_of_mem (hTR hw)) hxw)
  -- three colours for the small side
  have hcu : ((anchors G T u).image d).card < (range 3).card := by
    rw [card_range]
    have h1 : ((anchors G T u).image d).card ≤ degIn G T u := card_image_le
    omega
  obtain ⟨βu, hβu, hβu'⟩ := exists_notMem_of_card hcu
  have hcv : (insert βu ((anchors G T v).image d)).card < (range 3).card := by
    rw [card_range]
    have h1 : ((anchors G T v).image d).card ≤ degIn G T v := card_image_le
    have h2 := card_insert_le βu ((anchors G T v).image d)
    omega
  obtain ⟨βv, hβv, hβv'⟩ := exists_notMem_of_card hcv
  have hβuv : βv ≠ βu := fun h => hβv' (h ▸ mem_insert_self _ _)
  have hcg : (({βu, βv} : Finset ℕ)).card < (range 3).card := by
    rw [card_range]
    exact lt_of_le_of_lt card_le_two (by norm_num)
  obtain ⟨γ, hγ, hγ'⟩ := exists_notMem_of_card hcg
  have hγu : γ ≠ βu := fun h => hγ' (by simp [h])
  have hγv : γ ≠ βv := fun h => hγ' (by simp [h])
  -- build the colouring vertex by vertex
  have hT1 : ∀ w ∈ T, d w < 3 := fun w hw => hd1 w (hTR hw)
  have hT2 : ∀ w ∈ T, ∀ w' ∈ T, G.Adj w w' → d w ≠ d w' := fun w hw w' hw' =>
    hd2 w (hTR hw) w' (hTR hw')
  obtain ⟨e₁, h11, h12, h1u, h1T⟩ := extend_colouring (x := u) (a := βu) (hAT u huA) hT1 hT2
    (mem_range.mp hβu) (fun w hw h => hβu' (mem_image.mpr ⟨w, hw, h⟩))
  have hv1 : v ∉ insert u T := by
    rw [mem_insert]
    rintro (h | h)
    · exact huv h.symm
    · exact hAT v hvA h
  obtain ⟨e₂, h21, h22, h2v, h2S⟩ := extend_colouring (x := v) (a := βv) hv1 h11 h12
    (mem_range.mp hβv) (by
      intro w hw
      obtain ⟨hwS, hvw⟩ := mem_anchors.mp hw
      rcases mem_insert.mp hwS with rfl | h
      · exact absurd hvw.symm hnadj
      · rw [h1T w h]
        exact fun h' => hβv' (mem_insert_of_mem (mem_image.mpr ⟨w, mem_anchors.mpr ⟨h, hvw⟩, h'⟩)))
  have h2u : e₂ u = βu := by rw [h2S u (mem_insert_self _ _), h1u]
  have hp2 : p ∉ insert v (insert u T) := by
    simp only [mem_insert]
    rintro (h | h | h)
    · exact hAQ v hvA (h ▸ hp)
    · exact hAQ u huA (h ▸ hp)
    · exact hQT p hp h
  obtain ⟨e₃, h31, h32, h3p, h3S⟩ := extend_colouring (x := p) (a := βu) hp2 h21 h22
    (mem_range.mp hβu) (by
      intro w hw
      obtain ⟨hwS, hpw⟩ := mem_anchors.mp hw
      rcases mem_insert.mp hwS with rfl | h
      · rw [h2v]
        exact hβuv
      · rcases mem_insert.mp h with rfl | h
        · exact absurd hpw.symm hu.2.2.1
        · exact absurd hpw (hnoQT p hp w h))
  have h3u : e₃ u = βu := by
    rw [h3S u (mem_insert_of_mem (mem_insert_self _ _)), h2u]
  have h3v : e₃ v = βv := by rw [h3S v (mem_insert_self _ _), h2v]
  have hq3 : q ∉ insert p (insert v (insert u T)) := by
    simp only [mem_insert]
    rintro (h | h | h | h)
    · exact hpq h.symm
    · exact hAQ v hvA (h ▸ hq)
    · exact hAQ u huA (h ▸ hq)
    · exact hQT q hq h
  obtain ⟨e₄, h41, h42, h4q, h4S⟩ := extend_colouring (x := q) (a := βv) hq3 h31 h32
    (mem_range.mp hβv) (by
      intro w hw
      obtain ⟨hwS, hqw⟩ := mem_anchors.mp hw
      rcases mem_insert.mp hwS with rfl | h
      · rw [h3p]
        exact hβuv.symm
      · rcases mem_insert.mp h with rfl | h
        · exact absurd hqw.symm hv.2.2.1
        · rcases mem_insert.mp h with rfl | h
          · rw [h3u]
            exact hβuv.symm
          · exact absurd hqw (hnoQT q hq w h))
  have h4u : e₄ u = βu := by
    rw [h4S u (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))), h3u]
  have h4v : e₄ v = βv := by rw [h4S v (mem_insert_of_mem (mem_insert_self _ _)), h3v]
  have h4p : e₄ p = βu := by rw [h4S p (mem_insert_self _ _), h3p]
  have hz4 : z₁ ∉ insert q (insert p (insert v (insert u T))) := by
    simp only [mem_insert]
    rintro (h | h | h | h | h)
    · exact hz1q h
    · exact hz1p h
    · exact hAQ v hvA (h ▸ hz1Q)
    · exact hAQ u huA (h ▸ hz1Q)
    · exact hQT z₁ hz1Q h
  obtain ⟨e₅, h51, h52, -, -⟩ := extend_colouring (x := z₁) (a := γ) hz4 h41 h42
    (mem_range.mp hγ) (by
      intro w hw
      obtain ⟨hwS, hzw⟩ := mem_anchors.mp hw
      rcases mem_insert.mp hwS with rfl | h
      · rw [h4q]
        exact hγv.symm
      · rcases mem_insert.mp h with rfl | h
        · rw [h4p]
          exact hγu.symm
        · rcases mem_insert.mp h with rfl | h
          · rw [h4v]
            exact hγv.symm
          · rcases mem_insert.mp h with rfl | h
            · rw [h4u]
              exact hγu.symm
            · exact absurd hzw (hnoQT z₁ hz1Q w h))
  have hR'' : ColOn G (insert z₁ (insert q (insert p (insert v (insert u T))))) 3 :=
    ⟨e₅, h51, h52⟩
  -- the five-colour side
  have hz2A : z₂ ∉ A := fun h => hAQ z₂ h hz2Q
  have hA'' : ColOn G (insert z₂ ((A.erase u).erase v)) 5 := by
    refine colOn_of_free (v := z₂) (c := c) (a := c u) ?_ ?_ (hc1 u huA) ?_
    · intro x hx
      have := (mem_insert.mp (mem_erase.mp hx).2).resolve_left (mem_erase.mp hx).1
      exact hc1 x (mem_erase.mp (mem_erase.mp this).2).2
    · intro x hx w hw hxw
      have h1 := (mem_insert.mp (mem_erase.mp hx).2).resolve_left (mem_erase.mp hx).1
      have h2 := (mem_insert.mp (mem_erase.mp hw).2).resolve_left (mem_erase.mp hw).1
      exact hc2 x (mem_erase.mp (mem_erase.mp h1).2).2 w (mem_erase.mp (mem_erase.mp h2).2).2 hxw
    · intro w hw hwc
      obtain ⟨hwJ, hzw⟩ := mem_anchors.mp hw
      have h1 := (mem_insert.mp hwJ).resolve_left (G.ne_of_adj hzw).symm
      have hwv := (mem_erase.mp h1).1
      have hwu := (mem_erase.mp (mem_erase.mp h1).2).1
      have hwA := (mem_erase.mp (mem_erase.mp h1).2).2
      have huN : u ∈ anchors G A z₂ := mem_anchors.mpr ⟨huA, (hu.2.2.2 z₂ hz2Q hz2p).symm⟩
      rcases honly w (mem_anchors.mpr ⟨hwA, hzw⟩) ⟨u, huN, Ne.symm hwu, hwc.symm⟩ with h | h
      · exact hwu h
      · exact hwv h
  -- together they colour `U`
  refine hU.1 ((colOn_union_add hA'' hR'').mono ?_)
  intro x hx
  rw [← hf.union_insert_right] at hx
  rcases mem_union.mp hx with hxA | hxR
  · by_cases h1 : x = u
    · subst h1
      exact mem_union_right _ (by simp)
    · by_cases h2 : x = v
      · subst h2
        exact mem_union_right _ (by simp)
      · exact mem_union_left _ (mem_insert_of_mem (mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hxA⟩⟩))
  · by_cases hxQ : x ∈ Q
    · by_cases h1 : x = p
      · subst h1
        exact mem_union_right _ (by simp)
      · by_cases h2 : x = q
        · subst h2
          exact mem_union_right _ (by simp)
        · rcases hmemD x hxQ h1 h2 with rfl | rfl
          · exact mem_union_right _ (by simp)
          · exact mem_union_left _ (mem_insert_self _ _)
    · have hxR' : x ∈ R := by
        rcases mem_insert.mp hxR with rfl | h
        · exact absurd self_mem_markSet hxQ
        · exact h
      have hxT : x ∈ T := mem_sdiff.mpr ⟨hxR', hxQ⟩
      exact mem_union_right _ (by simp [hxT])

/-- **§2.2.**  With witnesses against two distinct members, each has exactly two neighbours in
`T` and exactly four in `A`. -/
theorem Optimal.two_witness_exact (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9)
    (hK : G.CliqueFree 6) (ho : Optimal G U y A R) {p q u v : V}
    (hp : p ∈ markSet G R y) (hq : q ∈ markSet G R y) (hpq : p ≠ q)
    (hu : Witness G U (markSet G R y) p u) (hv : Witness G U (markSet G R y) q v) :
    degIn G A u = 4 ∧ degIn G A v = 4 := by
  obtain ⟨hQ, -⟩ := ho.mark_clique hU hΔ hK
  have h1 := ho.two_witness_four hU hΔ hK hp hq hpq hu hv
  have h2 := ho.two_witness_four hU hΔ hK hq hp hpq.symm hv hu
  have h3 := ho.two_witness_T hU hΔ hK hp hq hpq hu hv
  have h4 := ho.two_witness_T hU hΔ hK hq hp hpq.symm hv hu
  have h5 := ho.witness_sum hΔ hp hQ.2 hu
  have h6 := ho.witness_sum hΔ hq hQ.2 hv
  omega

end BK9.K6Free

/-!
# The extra option

`Optimal.common_not_both`: with witnesses `u` against `p` and `v` against `q ≠ p`, a common
neighbour `t` of the mark is not adjacent to both `u` and `v`.  The proof swaps two colours on the
path `u, t, v`.
-/

open Finset

namespace BK9.K6Free

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable [Fintype V] {U A R : Finset V} {y : V}

/-- A vertex of `U` outside the mark that is adjacent to a member of the mark lies in `A`. -/
theorem Optimal.mem_left_of_adj (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9)
    (hK : G.CliqueFree 6) (ho : Optimal G U y A R) {z t : V} (hz : z ∈ markSet G R y)
    (ht : t ∈ U) (htQ : t ∉ markSet G R y) (hzt : G.Adj z t) : t ∈ A := by
  rw [← ho.1.union_insert_right] at ht
  rcases mem_union.mp ht with h | h
  · exact h
  · exact absurd (ho.mark_closed hU hΔ hK hz h hzt) htQ

/-- **§2.2, the extra option.**  A common neighbour of the mark does not see both witnesses. -/
theorem Optimal.common_not_both (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9)
    (hK : G.CliqueFree 6) (ho : Optimal G U y A R) {p q u v t : V}
    (hp : p ∈ markSet G R y) (hq : q ∈ markSet G R y) (hpq : p ≠ q)
    (hu : Witness G U (markSet G R y) p u) (hv : Witness G U (markSet G R y) q v)
    (ht : t ∈ U) (htQ : t ∉ markSet G R y) (htadj : ∀ x ∈ markSet G R y, G.Adj t x) :
    ¬ (G.Adj u t ∧ G.Adj v t) := by
  rintro ⟨hut, hvt⟩
  obtain ⟨hQ, -⟩ := ho.mark_clique hU hΔ hK
  have hf := ho.1
  have huv := hu.ne_of_ne hv hp hpq
  obtain ⟨z, hz, hzp, hzq⟩ := ho.exists_third hU hΔ hK p q
  have huA := ho.witness_mem hU hΔ hK hz hzp hu
  have hvA := ho.witness_mem hU hΔ hK hz hzq hv
  have htA := ho.mem_left_of_adj hU hΔ hK hp ht htQ (htadj p hp).symm
  have htu : t ≠ u := (G.ne_of_adj hut).symm
  have htv : t ≠ v := (G.ne_of_adj hvt).symm
  obtain ⟨hu4, hv4⟩ := ho.two_witness_exact hU hΔ hK hp hq hpq hu hv
  obtain ⟨c, hc1, hc2⟩ := hf.2.2.2.1
  obtain ⟨hsame, hnadj, -⟩ := ho.witnesses_same hU hΔ hK hp hq hz hzp hzq hu hv huv hc1 hc2
  have hab : c t ≠ c u := hc2 t htA u huA hut.symm
  -- sizes of the neighbourhoods off the path
  have hNu : ((anchors G A u).erase t).card = 3 := by
    rw [card_erase_of_mem (mem_anchors.mpr ⟨htA, hut⟩)]
    have : (anchors G A u).card = 4 := hu4
    omega
  have hNv : ((anchors G A v).erase t).card = 3 := by
    rw [card_erase_of_mem (mem_anchors.mpr ⟨htA, hvt⟩)]
    have : (anchors G A v).card = 4 := hv4
    omega
  have hNt : (((anchors G A t).erase u).erase v).card ≤ 3 := by
    have hAQ : Disjoint A (markSet G R y) := by
      rw [disjoint_left]
      intro x hxA hxQ
      rcases mem_insert.mp (markSet_subset hxQ) with rfl | h
      · exact hf.notMem_left hxA
      · exact disjoint_left.mp hf.2.2.1 hxA h
    have h4 : 4 ≤ degIn G (markSet G R y) t := by
      have hsub : markSet G R y ⊆ anchors G (markSet G R y) t := fun x hx =>
        mem_anchors.mpr ⟨hx, htadj x hx⟩
      have := card_le_card hsub
      rw [hQ.2] at this
      exact this
    have hsum := degIn_le_degree (G := G) (A ∪ markSet G R y) t
    rw [degIn_union hAQ] at hsum
    have := hΔ t
    have huN : u ∈ anchors G A t := mem_anchors.mpr ⟨huA, hut.symm⟩
    have hvN : v ∈ (anchors G A t).erase u :=
      mem_erase.mpr ⟨huv.symm, mem_anchors.mpr ⟨hvA, hvt.symm⟩⟩
    rw [card_erase_of_mem hvN, card_erase_of_mem huN]
    have : (anchors G A t).card = degIn G A t := rfl
    omega
  -- (ii) the colour of `t` is free at `u` off the path; same at `v`
  have key : ∀ {p' q' u' v' : V}, p' ∈ markSet G R y → q' ∈ markSet G R y → p' ≠ q' →
      Witness G U (markSet G R y) p' u' → Witness G U (markSet G R y) q' v' → u' ∈ A →
      G.Adj u' t → ((anchors G A u').erase t).card = 3 → c t ≠ c u' →
      ∀ w ∈ A, G.Adj u' w → w ≠ t → c w ≠ c t := by
    intro p' q' u' v' hp' hq' hpq' hu' hv' hu'A hu't hcard hab' w hw hu'w hwt hwc
    have huv' := hu'.ne_of_ne hv' hp' hpq'
    obtain ⟨z', hz', hz'p, hz'q⟩ := ho.exists_third hU hΔ hK p' q'
    obtain ⟨hsame', -, -⟩ :=
      ho.witnesses_same hU hΔ hK hp' hq' hz' hz'p hz'q hu' hv' huv' hc1 hc2
    have hlt : (insert (c u') (((anchors G A u').erase t).image c)).card < (range 5).card := by
      rw [card_range]
      have h1 : (((anchors G A u').erase t).image c).card ≤ 3 := hcard ▸ card_image_le
      have h2 := card_insert_le (c u') (((anchors G A u').erase t).image c)
      omega
    obtain ⟨b', hb', hnb'⟩ := exists_notMem_of_card hlt
    have hb'u : b' ≠ c u' := fun h => hnb' (h ▸ mem_insert_self _ _)
    have hb't : b' ≠ c t := by
      intro h
      exact hnb' (mem_insert_of_mem (mem_image.mpr
        ⟨w, mem_erase.mpr ⟨hwt, mem_anchors.mpr ⟨hw, hu'w⟩⟩, hwc.trans h.symm⟩))
    obtain ⟨h1, h2⟩ := update_proper (u := u') hc1 hc2 (mem_range.mp hb') (by
      intro x hx hxc
      by_cases hxt : x = t
      · exact hb't (hxt ▸ hxc).symm
      · exact hnb' (mem_insert_of_mem (mem_image.mpr ⟨x, mem_erase.mpr ⟨hxt, hx⟩, hxc⟩)))
    obtain ⟨hsame'', -, -⟩ :=
      ho.witnesses_same hU hΔ hK hp' hq' hz' hz'p hz'q hu' hv' huv' h1 h2
    rw [Function.update_self, Function.update_of_ne huv'.symm] at hsame''
    exact hb'u (hsame''.trans hsame'.symm)
  have hUo : ∀ w ∈ A, G.Adj u w → w ≠ t → c w ≠ c t :=
    key hp hq hpq hu hv huA hut hNu hab
  have hVo : ∀ w ∈ A, G.Adj v w → w ≠ t → c w ≠ c t :=
    key hq hp hpq.symm hv hu hvA hvt hNv (hsame ▸ hab)
  -- (i) the colour of `u` is free at `t` off the path
  have hTo : ∀ w ∈ A, G.Adj t w → w ≠ u → w ≠ v → c w ≠ c u := by
    intro w hw htw hwu hwv hwc
    have hlt : (insert (c t) ((((anchors G A t).erase u).erase v).image c)).card
        < (range 5).card := by
      rw [card_range]
      have h1 : ((((anchors G A t).erase u).erase v).image c).card ≤ 3 :=
        card_image_le.trans hNt
      have h2 := card_insert_le (c t) ((((anchors G A t).erase u).erase v).image c)
      omega
    obtain ⟨a', ha', hna'⟩ := exists_notMem_of_card hlt
    have ha't : a' ≠ c t := fun h => hna' (h ▸ mem_insert_self _ _)
    have ha'u : a' ≠ c u := by
      intro h
      exact hna' (mem_insert_of_mem (mem_image.mpr
        ⟨w, mem_erase.mpr ⟨hwv, mem_erase.mpr ⟨hwu, mem_anchors.mpr ⟨hw, htw⟩⟩⟩,
          hwc.trans h.symm⟩))
    -- recolour `t`, then `u`
    obtain ⟨h1, h2⟩ := update_proper (u := t) hc1 hc2 (mem_range.mp ha') (by
      intro x hx hxc
      by_cases hxu : x = u
      · exact ha'u (hxu ▸ hxc).symm
      · by_cases hxv : x = v
        · exact ha'u ((hxv ▸ hxc).symm.trans hsame.symm)
        · exact hna' (mem_insert_of_mem (mem_image.mpr
            ⟨x, mem_erase.mpr ⟨hxv, mem_erase.mpr ⟨hxu, hx⟩⟩, hxc⟩)))
    obtain ⟨h3, h4⟩ := update_proper (u := u) (a := c t) h1 h2 (hc1 t htA) (by
      intro x hx
      obtain ⟨hxA, hux⟩ := mem_anchors.mp hx
      by_cases hxt : x = t
      · subst hxt
        rw [Function.update_self]
        exact ha't
      · rw [Function.update_of_ne hxt]
        exact hUo x hxA hux hxt)
    obtain ⟨hsame', -, -⟩ := ho.witnesses_same hU hΔ hK hp hq hz hzp hzq hu hv huv h3 h4
    rw [Function.update_self, Function.update_of_ne huv.symm, Function.update_of_ne htv.symm]
      at hsame'
    exact hab (hsame'.trans hsame.symm)
  -- the swapped colouring
  let c₂ : V → ℕ := fun x => if x = t then c u else if x = u ∨ x = v then c t else c x
  have e_t : c₂ t = c u := by simp [c₂]
  have e_u : c₂ u = c t := by simp [c₂, htu.symm]
  have e_v : c₂ v = c t := by simp [c₂, htv.symm]
  have e_o : ∀ x, x ≠ t → x ≠ u → x ≠ v → c₂ x = c x := fun x h1 h2 h3 => by simp [c₂, h1, h2, h3]
  have h21 : ∀ x ∈ A, c₂ x < 5 := by
    intro x hx
    by_cases h1 : x = t
    · rw [h1, e_t]; exact hc1 u huA
    · by_cases h2 : x = u
      · rw [h2, e_u]; exact hc1 t htA
      · by_cases h3 : x = v
        · rw [h3, e_v]; exact hc1 t htA
        · rw [e_o x h1 h2 h3]; exact hc1 x hx
  have half : ∀ x ∈ A, ∀ w ∈ A, G.Adj x w → (x = t ∨ x = u ∨ x = v) → c₂ x ≠ c₂ w := by
    intro x hx w hw hxw hcase
    rcases hcase with rfl | rfl | rfl
    · by_cases h2 : w = u
      · rw [h2, e_t, e_u]; exact hab.symm
      · by_cases h3 : w = v
        · rw [h3, e_t, e_v]; exact hab.symm
        · rw [e_t, e_o w (G.ne_of_adj hxw).symm h2 h3]
          exact (hTo w hw hxw h2 h3).symm
    · by_cases h1 : w = t
      · rw [h1, e_u, e_t]; exact hab
      · by_cases h3 : w = v
        · exact absurd (h3 ▸ hxw) hnadj
        · rw [e_u, e_o w h1 (G.ne_of_adj hxw).symm h3]
          exact (hUo w hw hxw h1).symm
    · by_cases h1 : w = t
      · rw [h1, e_v, e_t]; exact hab
      · by_cases h2 : w = u
        · exact absurd (h2 ▸ hxw).symm hnadj
        · rw [e_v, e_o w h1 h2 (G.ne_of_adj hxw).symm]
          exact (hVo w hw hxw h1).symm
  have h22 : ∀ x ∈ A, ∀ w ∈ A, G.Adj x w → c₂ x ≠ c₂ w := by
    intro x hx w hw hxw
    by_cases hx' : x = t ∨ x = u ∨ x = v
    · exact half x hx w hw hxw hx'
    · by_cases hw' : w = t ∨ w = u ∨ w = v
      · exact (half w hw x hx hxw.symm hw').symm
      · push Not at hx' hw'
        rw [e_o x hx'.1 hx'.2.1 hx'.2.2, e_o w hw'.1 hw'.2.1 hw'.2.2]
        exact hc2 x hx w hw hxw
  -- at `p`, both `t` and `v` have a repeated colour in `c`
  have hvp : G.Adj v p := hv.2.2.2 p hp hpq
  have hvN : v ∈ anchors G A p := mem_anchors.mpr ⟨hvA, hvp.symm⟩
  have htN : t ∈ anchors G A p := mem_anchors.mpr ⟨htA, (htadj p hp).symm⟩
  have hrv := ho.witness_repeats hU hΔ hK hq hp hpq hv hc1 hc2
  obtain ⟨w', hw'N, hw'v, hw'c⟩ := ho.witness_repeats hU hΔ hK hq hp hpq hv h21 h22
  rw [e_v] at hw'c
  have hw't : w' ≠ t := by
    rintro rfl
    rw [e_t] at hw'c
    exact hab hw'c.symm
  have hw'u : w' ≠ u := by
    rintro rfl
    exact hu.2.2.1 (mem_anchors.mp hw'N).2.symm
  rw [e_o w' hw't hw'u hw'v] at hw'c
  have hrt : ∃ w ∈ anchors G A p, w ≠ t ∧ c w = c t := ⟨w', hw'N, hw't, hw'c⟩
  obtain ⟨heq, -⟩ := repeat_unique (N := anchors G A p) (c := c) (k := 5)
    (ho.mark_six hU hΔ hK hp) (ho.image_mark hU hΔ hK hp hc1 hc2) htN hvN htv hrt hrv
  exact hab (heq.trans hsame.symm)

end BK9.K6Free

/-!
# Permitted departures and the next mark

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

/-- **§2.2.**  Among any three members of the mark, one is permitted. -/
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

/-- **§2.2.**  If the mark has a unique common neighbour, among any two members one is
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

/-- **§2.3.**  Let `p` be permitted on the mark `Q` of an optimal state, and let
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
