import K6Free.Terminal
import K6Free.Assembly

/-!
# The reference state (v3 note A-021, §4)

`referenceState`: the hypothesis `ReferenceState G` of `K6Free.Assembly` holds for every graph
with `Δ ≤ 9` and no `K₆`.  Hence `k6free_colorable_of_matching`: the K₆-free theorem needs only
the matching theorem (note A-020).
-/

open Finset Relation

namespace BK9.K6Free

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable [Fintype V] {U : Finset V}

/-- In a state with a high, the highs of `Assembly` are exactly the vertices that are `High`. -/
theorem mem_highs_iff_high (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 6)
    {J R : Finset V} {h v : V} (hh : High G U J R h) : v ∈ highs G J ↔ High G U J R v := by
  have hJ : insert h (J.erase h) = J := insert_erase hh.1
  rw [mem_highs]
  constructor
  · rintro ⟨hvJ, hvc, hv6⟩
    refine ⟨hvJ, ?_⟩
    have := hh.2.of_high hU hΔ hK (v := v) (by rw [hJ]; exact hvJ) (by rw [hJ]; exact hvc)
      (by rw [hJ]; exact hv6)
    rwa [hJ] at this
  · rintro ⟨hvJ, hvo⟩
    refine ⟨hvJ, hvo.1.2.2.2.1, ?_⟩
    rw [← degIn_erase_self]
    exact (hvo.hole_degrees hU hΔ hK).1

/-- States reachable from a state with a high have a high. -/
theorem exists_high_of_reach (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 6)
    {s s' : Finset V × Finset V} (hs : ∃ y, High G U s.1 s.2 y)
    (hw : ReflTransGen (Step G U) s s') : ∃ y, High G U s'.1 s'.2 y := by
  induction hw with
  | refl => exact hs
  | tail _ hstep _ =>
    obtain ⟨y, p, hy, hp, hJ, hR⟩ := hstep
    exact ⟨p, hJ ▸ hR ▸ Step.high hU hΔ hK hy hp.1⟩

/-- **A-021 §4.**  Let `s₀` be terminal and `s` reachable from it.  For a high `y` of `s` with
mark `Q`, there are a clique `S ⊇ Q` of order at most five and a triangle `D ⊆ S` that is a
component of `G[R₀]`, such that `S = Q` and `D ⊆ Q`, or `S` has order five and `Q` has a unique
common neighbour. -/
theorem support_at_reference (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 6)
    {s s₀ : Finset V × Finset V}
    (hterm : ∀ c, ReflTransGen (Step G U) s₀ c → ReflTransGen (Step G U) c s₀)
    (hs : ReflTransGen (Step G U) s₀ s) {y : V} (hy : High G U s.1 s.2 y) :
    ∃ S D : Finset V, G.IsClique (S : Set V) ∧ S.card ≤ 5 ∧ markSet G s.2 y ⊆ S ∧ D ⊆ S ∧
      D ⊆ s₀.2 ∧ D.card = 3 ∧ (∀ q ∈ D, ∀ x ∈ s₀.2, G.Adj q x → x ∈ D) ∧
      ((S = markSet G s.2 y ∧ D ⊆ markSet G s.2 y) ∨
        (S.card = 5 ∧ UniqueCommon G U (markSet G s.2 y))) := by
  obtain ⟨p₀, -, hp₀⟩ := hy.2.exists_permitted hU hΔ hK
  have hstep : Step G U s (insert p₀ (s.1.erase y), (insert y s.2).erase p₀) :=
    ⟨y, p₀, hy, hp₀, rfl, rfl⟩
  have h1 := hterm _ (hs.tail hstep)
  obtain ⟨S₀, ht₀, hcase⟩ := tracked_cycle hU hΔ hK hy hp₀ h1 hs
  obtain ⟨M, p, ⟨y', A', R', ho', rfl⟩, hperm, hsub, hclosed, hS, hScard, hQS, hMS, halt⟩ := ht₀
  obtain ⟨hM, -⟩ := ho'.mark_clique hU hΔ hK
  obtain ⟨hQ, -⟩ := hy.2.mark_clique hU hΔ hK
  have hDcard : ((markSet G R' y').erase p).card = 3 := by
    rw [card_erase_of_mem hperm.1, hM.2]
  refine ⟨S₀, (markSet G R' y').erase p, hS, hScard, hQS,
    fun x hx => hMS (mem_erase.mp hx).2, hsub, hDcard, hclosed, ?_⟩
  rcases hcase with hSQ | h5
  · left
    refine ⟨hSQ, ?_⟩
    rcases halt with ⟨-, hMQ⟩ | ⟨h5, -⟩
    · rw [hMQ]
      exact erase_subset _ _
    · rw [hSQ, hQ.2] at h5
      omega
  · exact Or.inr h5

/-- **A-021 §4.**  `ReferenceState` holds: some optimal state has highs inducing a graph of
maximum degree at most one. -/
theorem referenceState (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 6) : ReferenceState G := by
  classical
  intro U hU ⟨h, A, R, ho⟩
  have hinit : ∃ y, High G U (insert h A, R).1 (insert h A, R).2 y :=
    ⟨h, mem_insert_self h A, by rw [erase_insert ho.1.notMem_left]; exact ho⟩
  obtain ⟨s₀, hreach₀, hterm⟩ := exists_terminal (Step G U) (insert h A, R)
  -- maximise the overlap of `J` with the reference `R₀`
  obtain ⟨s, hs, hmax⟩ := exists_max_image
    (univ.filter fun s : Finset V × Finset V => ReflTransGen (Step G U) s₀ s)
    (fun s => (s.1 ∩ s₀.2).card) ⟨s₀, mem_filter.mpr ⟨mem_univ _, ReflTransGen.refl⟩⟩
  have hs' : ReflTransGen (Step G U) s₀ s := (mem_filter.mp hs).2
  obtain ⟨h', hh'⟩ := exists_high_of_reach hU hΔ hK hinit (hreach₀.trans hs')
  -- every high lies in the reference `R₀`
  have hA : ∀ y, High G U s.1 s.2 y → y ∈ s₀.2 := by
    intro y hy
    by_contra hyR
    obtain ⟨hQ, -⟩ := hy.2.mark_clique hU hΔ hK
    obtain ⟨S, D, hS, hScard, hQS, hDS, hDR, hDcard, -, hcase⟩ :=
      support_at_reference hU hΔ hK hterm hs' hy
    have hex : ∃ p' ∈ markSet G s.2 y, p' ∈ s₀.2 ∧ Permitted G U (markSet G s.2 y) p' := by
      rcases hcase with ⟨-, hDQ⟩ | ⟨h5, huc⟩
      · obtain ⟨p', hp'D, hp'⟩ := hy.2.exists_permitted_three hU hΔ hK hDQ (by rw [hDcard])
        exact ⟨p', hDQ hp'D, hDR hp'D, hp'⟩
      · have hcard : 2 ≤ (markSet G s.2 y ∩ D).card := by
          have h1 := card_union_add_card_inter (markSet G s.2 y) D
          have h2 := card_le_card (union_subset hQS hDS)
          rw [hQ.2, hDcard] at h1
          omega
        obtain ⟨p', hp'X, hp'⟩ :=
          hy.2.exists_permitted_two hU hΔ hK huc inter_subset_left hcard
        exact ⟨p', (mem_inter.mp hp'X).1, hDR (mem_inter.mp hp'X).2, hp'⟩
    obtain ⟨p', hp'Q, hp'R, hp'⟩ := hex
    have hp'y : p' ≠ y := fun h => hyR (h ▸ hp'R)
    have hstep : Step G U s (insert p' (s.1.erase y), (insert y s.2).erase p') :=
      ⟨y, p', hy, hp', rfl, rfl⟩
    have hmem : (insert p' (s.1.erase y), (insert y s.2).erase p') ∈
        univ.filter fun s : Finset V × Finset V => ReflTransGen (Step G U) s₀ s :=
      mem_filter.mpr ⟨mem_univ _, hs'.tail hstep⟩
    have hle := hmax _ hmem
    have hp'J : p' ∉ s.1 := by
      intro hin
      have hp'S : p' ∈ s.2 := (mem_insert.mp (markSet_subset hp'Q)).resolve_left hp'y
      exact disjoint_left.mp hy.2.1.2.2.1 (mem_erase.mpr ⟨hp'y, hin⟩) hp'S
    have hsub : insert p' (s.1 ∩ s₀.2) ⊆ insert p' (s.1.erase y) ∩ s₀.2 := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_inter.mpr ⟨mem_insert_self _ _, hp'R⟩
      · obtain ⟨hxJ, hxR⟩ := mem_inter.mp hx
        exact mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨fun h => hyR (h ▸ hxR), hxJ⟩), hxR⟩
    have hcard := card_le_card hsub
    rw [card_insert_of_notMem (fun h => hp'J (mem_inter.mp h).1)] at hcard
    simp only at hle
    omega
  -- every high has at most one high neighbour
  refine ⟨h', s.1.erase h', s.2, hh'.2, ?_⟩
  rw [insert_erase hh'.1]
  intro y hyH
  have hy : High G U s.1 s.2 y := (mem_highs_iff_high hU hΔ hK hh').mp hyH
  obtain ⟨hQ, -⟩ := hy.2.mark_clique hU hΔ hK
  obtain ⟨S, D, hS, hScard, hQS, hDS, hDR, hDcard, hclosed, -⟩ :=
    support_at_reference hU hΔ hK hterm hs' hy
  have hyS : y ∈ S := hQS self_mem_markSet
  have hyR₀ : y ∈ s₀.2 := hA y hy
  have hyD : y ∈ D := by
    by_contra hyD
    obtain ⟨q, hq⟩ : D.Nonempty := card_pos.mp (by rw [hDcard]; norm_num)
    exact hyD (hclosed q hq y hyR₀ (hS (hDS hq) hyS (fun h => hyD (h ▸ hq))))
  -- high neighbours of `y` lie in `S`, outside the triangle of `y`, and differ from `y`
  have hPS : (markSet G s.2 y).erase y ⊆ S := fun x hx => hQS (mem_erase.mp hx).2
  have hsub : anchors G (highs G s.1) y ⊆ (S \ (markSet G s.2 y).erase y).erase y := by
    intro y' hy'
    obtain ⟨hy'H, hadj⟩ := mem_anchors.mp hy'
    have hy'h : High G U s.1 s.2 y' := (mem_highs_iff_high hU hΔ hK hh').mp hy'H
    have hy'D : y' ∈ D := hclosed y hyD y' (hA y' hy'h) hadj
    refine mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, mem_sdiff.mpr ⟨hDS hy'D, fun hin => ?_⟩⟩
    obtain ⟨hne, hQin⟩ := mem_erase.mp hin
    have hy'R : y' ∈ s.2 := (mem_insert.mp (markSet_subset hQin)).resolve_left hne
    exact disjoint_left.mp hy.2.1.2.2.1 (mem_erase.mpr ⟨hne, hy'h.1⟩) hy'R
  have h1 := card_le_card hsub
  have h2 : ((S \ (markSet G s.2 y).erase y).erase y).card
      = (S \ (markSet G s.2 y).erase y).card - 1 :=
    card_erase_of_mem (mem_sdiff.mpr ⟨hyS, fun h => (mem_erase.mp h).1 rfl⟩)
  have h3 : (S \ (markSet G s.2 y).erase y).card = S.card - 3 := by
    rw [card_sdiff_of_subset hPS, card_erase_of_mem self_mem_markSet, hQ.2]
  unfold degIn
  omega

/-- **The K₆-free theorem, relative to the matching theorem alone.**  A finite graph with maximum
degree at most nine and no `K₆` is 8-colourable, provided note A-020 holds for it. -/
theorem k6free_colorable_of_matching (hM : MatchingTheorem G) (hΔ : ∀ v, G.degree v ≤ 9)
    (hK : G.CliqueFree 6) : G.Colorable 8 :=
  k6free_colorable hM (referenceState hΔ hK) hΔ hK

end BK9.K6Free
