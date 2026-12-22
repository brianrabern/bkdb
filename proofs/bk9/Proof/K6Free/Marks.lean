import K6Free.States

/-!
# The mark at the hole (v3 note A-021, §1, last paragraph)

At an optimal state `(y, A, R)` the *mark* is `Q = {y} ∪ N_R(y)`.

* `Optimal.mark_clique`: `Q` is a four-clique.
* `Optimal.mark_closed`: no edge leaves `Q` inside `R + y`.
* `Optimal.move_in_mark`: every `p ∈ Q` is the hole of an optimal state with the same `A`.
* `Optimal.mark_six`: every member of `Q` has exactly six neighbours in `A`.
-/

open Finset

namespace BK9.K6Free

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
/-- A set with at most `k` vertices is `k`-colourable. -/
theorem colOn_of_card_le {S : Finset V} {k : ℕ} (h : S.card ≤ k) : ColOn G S k := by
  classical
  let e := S.equivFin
  refine ⟨fun v => if hv : v ∈ S then (e ⟨v, hv⟩).val else 0, ?_, ?_⟩
  · intro v hv
    simp only [hv, dite_true]
    exact lt_of_lt_of_le (e ⟨v, hv⟩).isLt h
  · intro u hu v hv huv heq
    simp only [hu, hv, dite_true] at heq
    have := e.injective (Fin.ext heq)
    exact G.ne_of_adj huv (congrArg Subtype.val this)

/-- The mark at the hole `y`: the hole with its neighbours in `R`. -/
def markSet (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) (y : V) : Finset V :=
  insert y (anchors G R y)

theorem markSet_subset {R : Finset V} {y : V} : markSet G R y ⊆ insert y R :=
  insert_subset_insert y (filter_subset _ _)

theorem self_mem_markSet {R : Finset V} {y : V} : y ∈ markSet G R y := mem_insert_self _ _

variable [Fintype V] {U A R : Finset V} {y : V}

/-- The mark is the four-clique of `Optimal.mark`, and its vertices have no other neighbour in
`R + y`. -/
theorem Optimal.mark_clique (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 6)
    (ho : Optimal G U y A R) :
    G.IsNClique 4 (markSet G R y) ∧ ∀ v ∈ markSet G R y, degIn G (insert y R) v = 3 := by
  obtain ⟨Q, hQR, hyQ, hQ, hQdeg⟩ := ho.mark hU hΔ hK
  have hd := (ho.hole_degrees hU hΔ hK).2
  have hsub : Q.erase y ⊆ anchors G R y := by
    intro x hx
    obtain ⟨hxy, hxQ⟩ := mem_erase.mp hx
    refine mem_anchors.mpr ⟨?_, hQ.1 hyQ hxQ (Ne.symm hxy)⟩
    rcases mem_insert.mp (hQR hxQ) with h | h
    · exact absurd h hxy
    · exact h
  have hcard : (anchors G R y).card ≤ (Q.erase y).card := by
    rw [card_erase_of_mem hyQ, hQ.2]
    exact hd.le
  have heq : Q.erase y = anchors G R y := eq_of_subset_of_card_le hsub hcard
  have hQeq : Q = markSet G R y := by
    unfold markSet
    rw [← heq, insert_erase hyQ]
  rw [← hQeq]
  exact ⟨hQ, hQdeg⟩

/-- No edge leaves the mark inside `R + y`. -/
theorem Optimal.mark_closed (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 6)
    (ho : Optimal G U y A R) {q x : V} (hq : q ∈ markSet G R y) (hx : x ∈ insert y R)
    (hqx : G.Adj q x) : x ∈ markSet G R y := by
  obtain ⟨hQ, hQdeg⟩ := ho.mark_clique hU hΔ hK
  have hsub : (markSet G R y).erase q ⊆ anchors G (insert y R) q := by
    intro z hz
    obtain ⟨hzq, hzQ⟩ := mem_erase.mp hz
    exact mem_anchors.mpr ⟨markSet_subset hzQ, hQ.1 hq hzQ (Ne.symm hzq)⟩
  have hcard : (anchors G (insert y R) q).card ≤ ((markSet G R y).erase q).card := by
    rw [card_erase_of_mem hq, hQ.2]
    exact (hQdeg q hq).le
  have heq := eq_of_subset_of_card_le hsub hcard
  have : x ∈ (markSet G R y).erase q := heq ▸ mem_anchors.mpr ⟨hx, hqx⟩
  exact (mem_erase.mp this).2

/-- Every member of the mark can be made the hole, keeping `A`: the rest of the mark is a
triangle and the rest of `R` is untouched. -/
theorem Optimal.move_in_mark (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 6)
    (ho : Optimal G U y A R) {p : V} (hp : p ∈ markSet G R y) :
    Optimal G U p A ((insert y R).erase p) := by
  obtain ⟨hQ, hQdeg⟩ := ho.mark_clique hU hΔ hK
  have hpJ : p ∈ insert y R := markSet_subset hp
  have hset : (insert y R).erase p = (markSet G R y).erase p ∪ (insert y R \ markSet G R y) := by
    ext x
    simp only [mem_erase, mem_union, mem_sdiff]
    constructor
    · rintro ⟨hxp, hx⟩
      by_cases hxQ : x ∈ markSet G R y
      · exact Or.inl ⟨hxp, hxQ⟩
      · exact Or.inr ⟨hx, hxQ⟩
    · rintro (⟨hxp, hxQ⟩ | ⟨hx, hxQ⟩)
      · exact ⟨hxp, markSet_subset hxQ⟩
      · exact ⟨fun h => hxQ (h ▸ hp), hx⟩
  have hcol : ColOn G ((insert y R).erase p) 3 := by
    rw [hset]
    refine colOn_union_of_no_edges ?_ ?_ ?_
    · refine colOn_of_card_le ?_
      rw [card_erase_of_mem hp, hQ.2]
    · refine ho.1.2.2.2.2.mono ?_
      intro x hx
      obtain ⟨hxJ, hxQ⟩ := mem_sdiff.mp hx
      rcases mem_insert.mp hxJ with rfl | h
      · exact absurd self_mem_markSet hxQ
      · exact h
    · intro u hu v hv _ huv
      exact (mem_sdiff.mp hv).2
        (ho.mark_closed hU hΔ hK (mem_erase.mp hu).2 (mem_sdiff.mp hv).1 huv)
  refine ⟨ho.1.move_right hpJ hcol, fun h' A' R' hf => ?_⟩
  have := ho.2 h' A' R' hf
  rw [cost_move_right ho.1 hpJ, (ho.hole_degrees hU hΔ hK).2, hQdeg p hp]
  push_cast
  omega

/-- Every member of the mark has exactly six neighbours in `A`. -/
theorem Optimal.mark_six (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 6)
    (ho : Optimal G U y A R) {p : V} (hp : p ∈ markSet G R y) : degIn G A p = 6 :=
  ((ho.move_in_mark hU hΔ hK hp).hole_degrees hU hΔ hK).1

/-- For every member `p` of the mark, `A + p` is not 5-colourable. -/
theorem Optimal.mark_not_colOn (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9)
    (hK : G.CliqueFree 6) (ho : Optimal G U y A R) {p : V} (hp : p ∈ markSet G R y) :
    ¬ ColOn G (insert p A) 5 :=
  (ho.move_in_mark hU hΔ hK hp).1.not_colOn_left hU

end BK9.K6Free
