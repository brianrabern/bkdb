import K6Free.Permitted

/-!
# States, steps and the tracked triangle (v3 note A-021, §§3–4)

A state is a pair `(J, R)`; `y` is *high* in it if `(y, J - y, R)` is optimal.  A step makes a high
`y` the hole and lets a permitted member `p` of its mark depart into `J`.

`Tracked Q R S` records, for one triangle followed along a walk that began with a departure from
the mark `Q`: the last mark `M` at that triangle, the last departure `p`, the current triangle
`M - p ⊆ R` (a component of `G[R]`), and the support `S ⊇ Q ∪ M`, a clique of order at most five.

* `exists_terminal`: every vertex of a finite digraph reaches a terminal strongly connected set.
* `Tracked.step`, `Tracked.reach`: the invariant survives steps, and a support of order five
  never changes again.
* `tracked_cycle`: after a closed walk through a second state `s₀`, either the support at `s₀` is
  `Q` itself, or it has order five and `Q` has a unique common neighbour.
-/

open Finset Relation

namespace BK9.K6Free

/-- In a finite digraph, every vertex reaches some `b` such that everything reachable from `b`
reaches `b` back. -/
theorem exists_terminal {α : Type*} [Finite α] (r : α → α → Prop) (a : α) :
    ∃ b, ReflTransGen r a b ∧ ∀ c, ReflTransGen r b c → ReflTransGen r c b := by
  classical
  have := Fintype.ofFinite α
  let reach : α → Finset α := fun x => univ.filter (ReflTransGen r x)
  have hmem : ∀ x z, z ∈ reach x ↔ ReflTransGen r x z := fun x z => by simp [reach]
  obtain ⟨b, hb, hmin⟩ := exists_min_image (reach a) (fun b => (reach b).card)
    ⟨a, (hmem a a).mpr ReflTransGen.refl⟩
  refine ⟨b, (hmem a b).mp hb, fun c hbc => ?_⟩
  have hc : c ∈ reach a := (hmem a c).mpr (((hmem a b).mp hb).trans hbc)
  have hsub : reach c ⊆ reach b := fun z hz => (hmem b z).mpr (hbc.trans ((hmem c z).mp hz))
  have heq : reach c = reach b := eq_of_subset_of_card_le hsub (hmin c hc)
  have : b ∈ reach c := heq ▸ (hmem b b).mpr ReflTransGen.refl
  exact (hmem c b).mp this

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `y` is high in the state `(J, R)`. -/
def High (G : SimpleGraph V) [DecidableRel G.Adj] (U J R : Finset V) (y : V) : Prop :=
  y ∈ J ∧ Optimal G U y (J.erase y) R

/-- One step: a high `y` becomes the hole and a permitted `p` of its mark departs into `J`. -/
def Step (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (s s' : Finset V × Finset V) : Prop :=
  ∃ y p, High G U s.1 s.2 y ∧ Permitted G U (markSet G s.2 y) p ∧
    s'.1 = insert p (s.1.erase y) ∧ s'.2 = (insert y s.2).erase p

/-- The invariant for one triangle followed along a walk (see the file header). -/
def Tracked (G : SimpleGraph V) [DecidableRel G.Adj] (U Q R S : Finset V) : Prop :=
  ∃ M p, (∃ y' A' R', Optimal G U y' A' R' ∧ M = markSet G R' y') ∧ Permitted G U M p ∧
    M.erase p ⊆ R ∧ (∀ q ∈ M.erase p, ∀ x ∈ R, G.Adj q x → x ∈ M.erase p) ∧
    G.IsClique (S : Set V) ∧ S.card ≤ 5 ∧ Q ⊆ S ∧ M ⊆ S ∧
    ((S = Q ∧ M = Q) ∨ (S.card = 5 ∧ ∀ t, CommonNbr G U M t ↔ (t ∈ S ∧ t ∉ M)))

variable [Fintype V] {U : Finset V}

/-- After a step the departed vertex is high in the new state. -/
theorem Step.high (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 6)
    {J R : Finset V} {y p : V} (hy : High G U J R y) (hp : p ∈ markSet G R y) :
    High G U (insert p (J.erase y)) ((insert y R).erase p) p := by
  refine ⟨mem_insert_self _ _, ?_⟩
  have hpn : p ∉ J.erase y := by
    intro h
    rcases mem_insert.mp (markSet_subset hp) with rfl | h'
    · exact (mem_erase.mp h).1 rfl
    · exact disjoint_left.mp hy.2.1.2.2.1 h h'
  rw [erase_insert hpn]
  exact hy.2.move_in_mark hU hΔ hK hp

/-- The triangle left after a departure from a mark, as tracked data. -/
theorem tracked_of_mark (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 6)
    {A R : Finset V} {y p : V} (ho : Optimal G U y A R)
    (_hp : Permitted G U (markSet G R y) p) :
    (markSet G R y).erase p ⊆ (insert y R).erase p ∧
      ∀ q ∈ (markSet G R y).erase p, ∀ x ∈ (insert y R).erase p, G.Adj q x →
        x ∈ (markSet G R y).erase p := by
  refine ⟨erase_subset_erase p markSet_subset, fun q hq x hx hqx => ?_⟩
  exact mem_erase.mpr ⟨(mem_erase.mp hx).1,
    ho.mark_closed hU hΔ hK (mem_erase.mp hq).2 (mem_erase.mp hx).2 hqx⟩

theorem tracked_base (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 6)
    {A R : Finset V} {y p : V} (ho : Optimal G U y A R)
    (hp : Permitted G U (markSet G R y) p) :
    Tracked G U (markSet G R y) ((insert y R).erase p) (markSet G R y) := by
  obtain ⟨hQ, -⟩ := ho.mark_clique hU hΔ hK
  obtain ⟨h1, h2⟩ := tracked_of_mark hU hΔ hK ho hp
  exact ⟨markSet G R y, p, ⟨y, A, R, ho, rfl⟩, hp, h1, h2, hQ.1, by rw [hQ.2]; norm_num,
    Subset.rfl, Subset.rfl, Or.inl ⟨rfl, rfl⟩⟩

/-- **A-021 §3 as an invariant.**  A step preserves `Tracked`; the support can only grow from the
first mark to a five-clique, and a support of order five never changes. -/
theorem Tracked.step (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 6)
    {Q R S A₂ : Finset V} {y₂ p₂ : V} (ht : Tracked G U Q R S) (hy : Optimal G U y₂ A₂ R)
    (hp₂ : Permitted G U (markSet G R y₂) p₂) :
    ∃ S', Tracked G U Q ((insert y₂ R).erase p₂) S' ∧ (S.card = 5 → S' = S) := by
  obtain ⟨M, p, ⟨y', A', R', ho', rfl⟩, hperm, hsub, hclosed, hS, hScard, hQS, hMS, halt⟩ := ht
  obtain ⟨hM, -⟩ := ho'.mark_clique hU hΔ hK
  obtain ⟨hQ₂, -⟩ := hy.mark_clique hU hΔ hK
  obtain ⟨hn1, hn2⟩ := tracked_of_mark hU hΔ hK hy hp₂
  have hpM : p ∈ markSet G R' y' := hperm.1
  have hy₂R : y₂ ∉ R := hy.1.notMem_right
  have hΔcard : ((markSet G R' y').erase p).card = 3 := by
    rw [card_erase_of_mem hpM, hM.2]
  have hanch : (anchors G R y₂).card = 3 := (hy.hole_degrees hU hΔ hK).2
  by_cases hvis : anchors G R y₂ = (markSet G R' y').erase p
  · -- a visit to the tracked triangle
    have hQ₂eq : markSet G R y₂ = insert y₂ ((markSet G R' y').erase p) := by
      unfold markSet at hvis ⊢
      rw [hvis]
    have hy₂M : y₂ ∉ markSet G R' y' ∨ y₂ = p := by
      by_cases h : y₂ = p
      · exact Or.inr h
      · exact Or.inl fun hin => hy₂R (hsub (mem_erase.mpr ⟨h, hin⟩))
    by_cases hyp : y₂ = p
    · -- the mark is unchanged
      have hsame : markSet G R y₂ = markSet G R' y' := by
        rw [hQ₂eq, hyp, insert_erase hpM]
      refine ⟨S, ⟨markSet G R y₂, p₂, ⟨y₂, A₂, R, hy, rfl⟩, hp₂, hn1, hn2, hS, hScard, hQS,
        hsame ▸ hMS, ?_⟩, fun _ => rfl⟩
      rw [hsame]
      exact halt
    · -- the mark changes
      have hy₂M' : y₂ ∉ markSet G R' y' := hy₂M.resolve_right hyp
      obtain ⟨hadj, hcomm, huniq⟩ := next_mark hU hΔ hK ho' hy hperm hQ₂eq hyp
      have hy₂adj : ∀ x ∈ markSet G R' y', G.Adj y₂ x := by
        intro x hx
        by_cases hxp : x = p
        · exact hxp ▸ hadj
        · have hx' : x ∈ markSet G R y₂ := hQ₂eq ▸ mem_insert_of_mem (mem_erase.mpr ⟨hxp, hx⟩)
          exact hQ₂.1 self_mem_markSet hx' (fun h => hy₂M' (h ▸ hx))
      have hQ₂sub : ∀ T : Finset V, y₂ ∈ T → markSet G R' y' ⊆ T → markSet G R y₂ ⊆ T := by
        intro T h1 h2 x hx
        rw [hQ₂eq, mem_insert] at hx
        rcases hx with rfl | hx
        · exact h1
        · exact h2 (mem_erase.mp hx).2
      rcases halt with ⟨hSQ, hMQ⟩ | ⟨hS5, hcn⟩
      · -- first change: the support becomes a five-clique
        have hSM : S = markSet G R' y' := hSQ.trans hMQ.symm
        refine ⟨insert y₂ S, ⟨markSet G R y₂, p₂, ⟨y₂, A₂, R, hy, rfl⟩, hp₂, hn1, hn2, ?_, ?_,
          hQS.trans (subset_insert _ _), hQ₂sub _ (mem_insert_self _ _)
            (hMS.trans (subset_insert _ _)), Or.inr ⟨?_, fun t => ⟨fun ht => ?_, fun ht => ?_⟩⟩⟩,
          fun h5 => ?_⟩
        · intro a ha b hb hab
          simp only [coe_insert, Set.mem_insert_iff, mem_coe] at ha hb
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · exact absurd rfl hab
          · exact hy₂adj b (hSM ▸ hb)
          · exact (hy₂adj a (hSM ▸ ha)).symm
          · exact hS ha hb hab
        · rw [card_insert_of_notMem (hSM ▸ hy₂M'), hSM, hM.2]
        · rw [card_insert_of_notMem (hSM ▸ hy₂M'), hSM, hM.2]
        · have := huniq t ht
          subst this
          exact ⟨mem_insert_of_mem (hSM ▸ hpM), hcomm.2.1⟩
        · obtain ⟨htS, htQ⟩ := ht
          rw [hQ₂eq, mem_insert, not_or] at htQ
          have htM : t ∈ markSet G R' y' := by
            rcases mem_insert.mp htS with h | h
            · exact absurd h htQ.1
            · exact hSM ▸ h
          have : t = p := by
            by_contra hne
            exact htQ.2 (mem_erase.mpr ⟨hne, htM⟩)
          exact this ▸ hcomm
        · rw [hSM, hM.2] at h5
          omega
      · -- later change: the new high is the fifth vertex of the support
        have hy₂S : y₂ ∈ S := ((hcn y₂).mp ⟨hy.1.1, hy₂M', hy₂adj⟩).1
        have hQ₂S : markSet G R y₂ ⊆ S := hQ₂sub S hy₂S hMS
        refine ⟨S, ⟨markSet G R y₂, p₂, ⟨y₂, A₂, R, hy, rfl⟩, hp₂, hn1, hn2, hS, hScard, hQS,
          hQ₂S, Or.inr ⟨hS5, fun t => ⟨fun ht => ?_, fun ht => ?_⟩⟩⟩, fun _ => rfl⟩
        · have := huniq t ht
          subst this
          exact ⟨hMS hpM, hcomm.2.1⟩
        · have hcard1 : (S \ markSet G R y₂).card ≤ 1 := by
            rw [card_sdiff_of_subset hQ₂S, hS5, hQ₂.2]
          have htp : t = p := card_le_one.mp hcard1 t (mem_sdiff.mpr ht) p
            (mem_sdiff.mpr ⟨hMS hpM, hcomm.2.1⟩)
          exact htp ▸ hcomm
  · -- not a visit: the new vertex of `R` sees nothing of the tracked triangle
    have hno : ∀ q ∈ (markSet G R' y').erase p, ¬ G.Adj y₂ q := by
      intro q hq hadj
      apply hvis
      symm
      refine eq_of_subset_of_card_le (fun q' hq' => ?_) (by rw [hanch, hΔcard])
      have hqQ₂ : q ∈ markSet G R y₂ :=
        mem_insert_of_mem (mem_anchors.mpr ⟨hsub hq, hadj⟩)
      have hq'Q₂ : q' ∈ markSet G R y₂ := by
        by_cases h : q' = q
        · exact h ▸ hqQ₂
        · exact hy.mark_closed hU hΔ hK hqQ₂ (mem_insert_of_mem (hsub hq'))
            (hM.1 (mem_erase.mp hq).2 (mem_erase.mp hq').2 (Ne.symm h))
      rcases mem_insert.mp hq'Q₂ with h | h
      · exact absurd (h ▸ hsub hq') hy₂R
      · exact h
    have hp₂Δ : p₂ ∉ (markSet G R' y').erase p := by
      intro h
      rcases mem_insert.mp hp₂.1 with h' | h'
      · exact hy₂R (h' ▸ hsub h)
      · exact hno p₂ h (mem_anchors.mp h').2
    refine ⟨S, ⟨markSet G R' y', p, ⟨y', A', R', ho', rfl⟩, hperm, ?_, ?_, hS, hScard, hQS, hMS,
      halt⟩, fun _ => rfl⟩
    · intro x hx
      exact mem_erase.mpr ⟨fun h => hp₂Δ (h ▸ hx), mem_insert_of_mem (hsub hx)⟩
    · intro q hq x hx hqx
      rcases mem_insert.mp (mem_erase.mp hx).2 with rfl | h
      · exact absurd hqx.symm (hno q hq)
      · exact hclosed q hq x h hqx

/-- `Tracked` along a walk. -/
theorem Tracked.reach (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 6)
    {Q S : Finset V} {s s' : Finset V × Finset V} (ht : Tracked G U Q s.2 S)
    (hw : ReflTransGen (Step G U) s s') :
    ∃ S', Tracked G U Q s'.2 S' ∧ (S.card = 5 → S' = S) := by
  induction hw with
  | refl => exact ⟨S, ht, fun _ => rfl⟩
  | tail _ hstep ih =>
    obtain ⟨S₁, ht₁, h₁⟩ := ih
    obtain ⟨y, p, hy, hp, -, hR⟩ := hstep
    obtain ⟨S₂, ht₂, h₂⟩ := ht₁.step hU hΔ hK hy.2 hp
    refine ⟨S₂, hR ▸ ht₂, fun h5 => ?_⟩
    have := h₁ h5
    rw [h₂ (this ▸ h5), this]

/-- **A-021 §4, the support of one label.**  Start at a state `s` with a high `y` and mark `Q`,
let a permitted `p₀` depart, walk to `s₀` and back to `s`.  Then the tracked support at `s₀` is
`Q` itself, or it has order five and `Q` has a unique common neighbour. -/
theorem tracked_cycle (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 6)
    {s s₀ : Finset V × Finset V} {y p₀ : V} (hy : High G U s.1 s.2 y)
    (hp₀ : Permitted G U (markSet G s.2 y) p₀)
    (h1 : ReflTransGen (Step G U) (insert p₀ (s.1.erase y), (insert y s.2).erase p₀) s₀)
    (h2 : ReflTransGen (Step G U) s₀ s) :
    ∃ S₀, Tracked G U (markSet G s.2 y) s₀.2 S₀ ∧
      (S₀ = markSet G s.2 y ∨ (S₀.card = 5 ∧ UniqueCommon G U (markSet G s.2 y))) := by
  obtain ⟨hQ, -⟩ := hy.2.mark_clique hU hΔ hK
  obtain ⟨S₀, ht₀, -⟩ := (tracked_base hU hΔ hK hy.2 hp₀).reach hU hΔ hK
    (s := (insert p₀ (s.1.erase y), (insert y s.2).erase p₀)) h1
  refine ⟨S₀, ht₀, ?_⟩
  by_cases h5 : S₀.card = 5
  swap
  · left
    obtain ⟨M, p, -, -, -, -, -, -, -, -, halt⟩ := ht₀
    rcases halt with ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h h5
  right
  refine ⟨h5, ?_⟩
  obtain ⟨S₁, ht₁, hmono⟩ := ht₀.reach hU hΔ hK h2
  have hS₁ : S₁ = S₀ := hmono h5
  subst hS₁
  obtain ⟨M, p, ⟨y', A', R', ho', rfl⟩, hperm, hsub, hclosed, hS, -, hQS, hMS, halt⟩ := ht₁
  obtain ⟨hM, -⟩ := ho'.mark_clique hU hΔ hK
  have hpM : p ∈ markSet G R' y' := hperm.1
  have hyR : y ∉ s.2 := hy.2.1.notMem_right
  have hanch : (anchors G s.2 y).card = 3 := (hy.2.hole_degrees hU hΔ hK).2
  have hΔcard : ((markSet G R' y').erase p).card = 3 := by
    rw [card_erase_of_mem hpM, hM.2]
  -- the two triangles inside the support meet
  have hPsub : anchors G s.2 y ⊆ S₁ := fun x hx => hQS (mem_insert_of_mem hx)
  have hDsub : (markSet G R' y').erase p ⊆ S₁ := fun x hx => hMS (mem_erase.mp hx).2
  have hmeet : ((anchors G s.2 y) ∩ ((markSet G R' y').erase p)).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hdisj : Disjoint (anchors G s.2 y) ((markSet G R' y').erase p) :=
      disjoint_iff_inter_eq_empty.mpr hemp
    have := card_le_card (union_subset hPsub hDsub)
    rw [card_union_of_disjoint hdisj, hanch, hΔcard, h5] at this
    omega
  obtain ⟨x, hx⟩ := hmeet
  obtain ⟨hxP, hxD⟩ := mem_inter.mp hx
  have hvis : anchors G s.2 y = (markSet G R' y').erase p := by
    symm
    refine eq_of_subset_of_card_le (fun q' hq' => ?_) (by rw [hanch, hΔcard])
    have hq'Q : q' ∈ markSet G s.2 y := by
      by_cases h : q' = x
      · exact h ▸ mem_insert_of_mem hxP
      · exact hy.2.mark_closed hU hΔ hK (mem_insert_of_mem hxP) (mem_insert_of_mem (hsub hq'))
          (hM.1 (mem_erase.mp hxD).2 (mem_erase.mp hq').2 (Ne.symm h))
    rcases mem_insert.mp hq'Q with h | h
    · exact absurd (h ▸ hsub hq') hyR
    · exact h
  have hQeq : markSet G s.2 y = insert y ((markSet G R' y').erase p) := by
    unfold markSet at hvis ⊢
    rw [hvis]
  by_cases hyp : y = p
  · have hsame : markSet G s.2 y = markSet G R' y' := by
      rw [hQeq, hyp, insert_erase hpM]
    rcases halt with ⟨hSQ, -⟩ | ⟨-, hcn⟩
    · rw [hSQ, hQ.2] at h5
      omega
    · rw [hsame]
      have hcard1 : (S₁ \ markSet G R' y').card = 1 := by
        rw [card_sdiff_of_subset hMS, h5, hM.2]
      obtain ⟨t, ht⟩ := card_eq_one.mp hcard1
      have htmem : t ∈ S₁ \ markSet G R' y' := ht ▸ mem_singleton_self t
      refine ⟨t, (hcn t).mpr (mem_sdiff.mp htmem), fun t' ht' => ?_⟩
      have : t' ∈ S₁ \ markSet G R' y' := mem_sdiff.mpr ((hcn t').mp ht')
      rw [ht] at this
      exact mem_singleton.mp this
  · obtain ⟨-, hcomm, huniq⟩ := next_mark hU hΔ hK ho' hy.2 hperm hQeq hyp
    exact ⟨p, hcomm, huniq⟩

end BK9.K6Free
