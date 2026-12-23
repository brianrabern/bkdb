import BK9

/-! # The (4,3) partition at degree eight

Adapted from the optimal partitions and repeated-colour argument in
BK9.Partition and BK9.Witnesses. The general colouring lemmas, marks,
edges and witnesses come from those modules.
-/
open Finset Relation
open BK9.K6Free (e2 e2_insert e2_erase colOn_union_add colOn_split
  colOn_union_of_no_edges colOn_of_degIn_lt colOn_erase_of_adj degIn_insert_self
  degIn_erase_self tight_clique colOn_of_card_le markSet markSet_subset self_mem_markSet
  colOn_union_of_degIn_lt Witness colOn_of_free image_anchors_eq_range anchors_insert_self
  repeat_unique)

namespace BK9.Eight
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
/-- Twice the cost `e(A) + e(R) - 2|A|` of the proof. -/
def cost (G : SimpleGraph V) [DecidableRel G.Adj] (A R : Finset V) : ℤ :=
  (e2 G A : ℤ) + (e2 G R : ℤ) - 4 * (A.card : ℤ)

/-- A state: hole `h`, four-colourable `A`, three-colourable `R`, partitioning `U - h`. -/
def Feasible (G : SimpleGraph V) (U : Finset V) (h : V) (A R : Finset V) : Prop :=
  h ∈ U ∧ A ∪ R = U.erase h ∧ Disjoint A R ∧ ColOn G A 4 ∧ ColOn G R 3

/-- A state of minimum cost over all states of `U`. -/
def Optimal (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (h : V) (A R : Finset V) :
    Prop :=
  Feasible G U h A R ∧ ∀ h' A' R', Feasible G U h' A' R' → cost G A R ≤ cost G A' R'

theorem exists_optimal [Fintype V] {U : Finset V} (hU : Crit G 7 U) :
    ∃ h A R, Optimal G U h A R := by
  classical
  obtain ⟨h, hh⟩ := hU.nonempty
  obtain ⟨A, R, hAR, hdis, hA, hR⟩ := colOn_split (a := 4) (r := 3) (hU.2 h hh)
  let s : Finset (V × Finset V × Finset V) :=
    univ.filter fun t => Feasible G U t.1 t.2.1 t.2.2
  have hne : s.Nonempty := ⟨(h, A, R), mem_filter.mpr ⟨mem_univ _, hh, hAR, hdis, hA, hR⟩⟩
  obtain ⟨t, ht, hmin⟩ := exists_min_image s (fun t => cost G t.2.1 t.2.2) hne
  refine ⟨t.1, t.2.1, t.2.2, (mem_filter.mp ht).2, fun h' A' R' hf => ?_⟩
  exact hmin (h', A', R') (mem_filter.mpr ⟨mem_univ _, hf⟩)

/-! ### Bookkeeping for a state -/

section Feasible

variable {U A R : Finset V} {h : V}

omit [DecidableRel G.Adj] in
theorem Feasible.notMem_left (hf : Feasible G U h A R) : h ∉ A := fun hA =>
  (mem_erase.mp (hf.2.1 ▸ mem_union_left R hA)).1 rfl

omit [DecidableRel G.Adj] in
theorem Feasible.notMem_right (hf : Feasible G U h A R) : h ∉ R := fun hR =>
  (mem_erase.mp (hf.2.1 ▸ mem_union_right A hR)).1 rfl

omit [DecidableRel G.Adj] in
theorem Feasible.insert_left_union (hf : Feasible G U h A R) : insert h A ∪ R = U := by
  rw [insert_union, hf.2.1, insert_erase hf.1]

omit [DecidableRel G.Adj] in
theorem Feasible.union_insert_right (hf : Feasible G U h A R) : A ∪ insert h R = U := by
  rw [union_insert, hf.2.1, insert_erase hf.1]

omit [DecidableRel G.Adj] in
theorem Feasible.not_colOn_left (hU : Crit G 7 U) (hf : Feasible G U h A R) :
    ¬ ColOn G (insert h A) 4 := fun hc =>
  hU.1 (hf.insert_left_union ▸ colOn_union_add hc hf.2.2.2.2)

omit [DecidableRel G.Adj] in
theorem Feasible.not_colOn_right (hU : Crit G 7 U) (hf : Feasible G U h A R) :
    ¬ ColOn G (insert h R) 3 := fun hc =>
  hU.1 (hf.union_insert_right ▸ colOn_union_add hf.2.2.2.1 hc)

theorem Feasible.four_le (hU : Crit G 7 U) (hf : Feasible G U h A R) : 4 ≤ degIn G A h := by
  by_contra hlt
  refine hf.not_colOn_left hU (colOn_of_degIn_lt (v := h) ?_ ?_)
  · rw [erase_insert hf.notMem_left]
    exact hf.2.2.2.1
  · rw [degIn_insert_self]
    exact not_le.mp hlt

theorem Feasible.three_le (hU : Crit G 7 U) (hf : Feasible G U h A R) : 3 ≤ degIn G R h := by
  by_contra hlt
  refine hf.not_colOn_right hU (colOn_of_degIn_lt (v := h) ?_ ?_)
  · rw [erase_insert hf.notMem_right]
    exact hf.2.2.2.2
  · rw [degIn_insert_self]
    exact not_le.mp hlt

theorem Feasible.degIn_add_le [Fintype V] (hf : Feasible G U h A R) :
    degIn G A h + degIn G R h ≤ G.degree h := by
  rw [← degIn_union hf.2.2.1]
  exact degIn_le_degree _ _

omit [DecidableRel G.Adj] in
/-- Moving the hole inside `J = A + h`: if `J - v` is 4-colourable then `(v, J - v, R)` is a
state. -/
theorem Feasible.move_left (hf : Feasible G U h A R) {v : V} (hv : v ∈ insert h A)
    (hc : ColOn G ((insert h A).erase v) 4) : Feasible G U v ((insert h A).erase v) R := by
  have hvU : v ∈ U := hf.insert_left_union ▸ mem_union_left R hv
  have hvR : v ∉ R := by
    intro hvR
    rcases mem_insert.mp hv with rfl | hvA
    · exact hf.notMem_right hvR
    · exact disjoint_left.mp hf.2.2.1 hvA hvR
  refine ⟨hvU, ?_, ?_, hc, hf.2.2.2.2⟩
  · rw [← hf.insert_left_union, erase_union_distrib, erase_eq_of_notMem hvR]
  · rw [disjoint_left]
    intro x hx hxR
    rcases mem_insert.mp (mem_erase.mp hx).2 with rfl | hxA
    · exact hf.notMem_right hxR
    · exact disjoint_left.mp hf.2.2.1 hxA hxR

omit [DecidableRel G.Adj] in
/-- Moving the hole inside `R + h`. -/
theorem Feasible.move_right (hf : Feasible G U h A R) {v : V} (hv : v ∈ insert h R)
    (hc : ColOn G ((insert h R).erase v) 3) : Feasible G U v A ((insert h R).erase v) := by
  have hvU : v ∈ U := hf.union_insert_right ▸ mem_union_right A hv
  have hvA : v ∉ A := by
    intro hvA
    rcases mem_insert.mp hv with rfl | hvR
    · exact hf.notMem_left hvA
    · exact disjoint_left.mp hf.2.2.1 hvA hvR
  refine ⟨hvU, ?_, ?_, hf.2.2.2.1, hc⟩
  · rw [← hf.union_insert_right, erase_union_distrib, erase_eq_of_notMem hvA]
  · rw [disjoint_left]
    intro x hxA hx
    rcases mem_insert.mp (mem_erase.mp hx).2 with rfl | hxR
    · exact hf.notMem_left hxA
    · exact disjoint_left.mp hf.2.2.1 hxA hxR

theorem cost_move_left (hf : Feasible G U h A R) {v : V} (hv : v ∈ insert h A) :
    cost G ((insert h A).erase v) R
      = cost G A R + 2 * (degIn G A h : ℤ) - 2 * (degIn G (insert h A) v : ℤ) := by
  have h1 := e2_erase (G := G) hv
  have h2 := e2_insert (G := G) hf.notMem_left
  have h3 : ((insert h A).erase v).card = A.card := by
    rw [card_erase_of_mem hv, card_insert_of_notMem hf.notMem_left]
    rfl
  unfold cost
  rw [h3]
  omega

theorem cost_move_right (hf : Feasible G U h A R) {v : V} (hv : v ∈ insert h R) :
    cost G A ((insert h R).erase v)
      = cost G A R + 2 * (degIn G R h : ℤ) - 2 * (degIn G (insert h R) v : ℤ) := by
  have h1 := e2_erase (G := G) hv
  have h2 := e2_insert (G := G) hf.notMem_right
  unfold cost
  omega

end Feasible

/-! ### The optimum -/

section Optimal

variable {U A R : Finset V} {h : V}

/-- At an optimum no vertex that can be made the hole within `A + h` has more neighbours there
than `h`. -/
theorem Optimal.degIn_left_le (ho : Optimal G U h A R) {v : V} (hv : v ∈ insert h A)
    (hc : ColOn G ((insert h A).erase v) 4) : degIn G (insert h A) v ≤ degIn G A h := by
  have := ho.2 _ _ _ (ho.1.move_left hv hc)
  rw [cost_move_left ho.1 hv] at this
  omega

theorem Optimal.degIn_right_le (ho : Optimal G U h A R) {v : V} (hv : v ∈ insert h R)
    (hc : ColOn G ((insert h R).erase v) 3) : degIn G (insert h R) v ≤ degIn G R h := by
  have := ho.2 _ _ _ (ho.1.move_right hv hc)
  rw [cost_move_right ho.1 hv] at this
  omega

variable [Fintype V]

/-- At an optimal state of a graph with `Δ ≤ 8` and no `K₅`, the
hole has exactly five neighbours in `A` and three in `R`. -/
theorem Optimal.hole_degrees (hU : Crit G 7 U) (hΔ : ∀ v, G.degree v ≤ 8)
    (hK : G.CliqueFree 5) (ho : Optimal G U h A R) :
    degIn G A h = 5 ∧ degIn G R h = 3 := by
  have h5 := ho.1.four_le hU
  have h3 := ho.1.three_le hU
  have hsum := (ho.1.degIn_add_le).trans (hΔ h)
  have h6 : degIn G A h ≠ 4 := by
    intro heq
    obtain ⟨Q, -, -, hQ, -⟩ := tight_clique (k := 4) (by norm_num) (mem_insert_self h A)
      (ho.1.not_colOn_left hU)
      (by rw [erase_insert ho.1.notMem_left]; exact ho.1.2.2.2.1)
      (by rw [degIn_insert_self]; exact heq)
      (fun v hv hc => heq ▸ ho.degIn_left_le hv hc)
    exact hK Q hQ
  omega

/-- **§2.1, the mark.**  The hole lies in a four-clique `Q ⊆ R + h` whose vertices have no
further neighbour in `R + h`: the three neighbours of the hole in `R` form a triangle component
of `G[R]`. -/
theorem Optimal.mark (hU : Crit G 7 U) (hΔ : ∀ v, G.degree v ≤ 8) (hK : G.CliqueFree 5)
    (ho : Optimal G U h A R) :
    ∃ Q ⊆ insert h R, h ∈ Q ∧ G.IsNClique 4 Q ∧ ∀ v ∈ Q, degIn G (insert h R) v = 3 := by
  have hd := (ho.hole_degrees hU hΔ hK).2
  exact tight_clique (k := 3) le_rfl (mem_insert_self h R) (ho.1.not_colOn_right hU)
    (by rw [erase_insert ho.1.notMem_right]; exact ho.1.2.2.2.2)
    (by rw [degIn_insert_self]; exact hd)
    (fun v hv hc => hd ▸ ho.degIn_right_le hv hc)

/-- **§2.1, removable vertices.**  With `J = A + h`: if `J - v` is 4-colourable then `v` has
four or five neighbours in `J`. -/
theorem Optimal.removable_degree (hU : Crit G 7 U) (hΔ : ∀ v, G.degree v ≤ 8)
    (hK : G.CliqueFree 5) (ho : Optimal G U h A R) {v : V} (hv : v ∈ insert h A)
    (hc : ColOn G ((insert h A).erase v) 4) :
    degIn G (insert h A) v = 4 ∨ degIn G (insert h A) v = 5 := by
  have h1 := ho.degIn_left_le hv hc
  rw [(ho.hole_degrees hU hΔ hK).1] at h1
  have h2 : 4 ≤ degIn G (insert h A) v := by
    by_contra hlt
    exact ho.1.not_colOn_left hU (colOn_of_degIn_lt hc (not_le.mp hlt))
  omega

/-- A removable vertex of `J = A + h` with five neighbours in `J` (a *high*) is the hole of an
optimal state with the same `R`. -/
theorem Optimal.of_high (hU : Crit G 7 U) (hΔ : ∀ v, G.degree v ≤ 8) (hK : G.CliqueFree 5)
    (ho : Optimal G U h A R) {v : V} (hv : v ∈ insert h A)
    (hc : ColOn G ((insert h A).erase v) 4) (h6 : degIn G (insert h A) v = 5) :
    Optimal G U v ((insert h A).erase v) R := by
  refine ⟨ho.1.move_left hv hc, fun h' A' R' hf => ?_⟩
  have := ho.2 h' A' R' hf
  rw [cost_move_left ho.1 hv, (ho.hole_degrees hU hΔ hK).1, h6]
  push_cast
  omega

end Optimal

end BK9.Eight

namespace BK9.Eight

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable [Fintype V] {U A R : Finset V} {y : V}

/-- The mark is the four-clique of `Optimal.mark`, and its vertices have no other neighbour in
`R + y`. -/
theorem Optimal.mark_clique (hU : Crit G 7 U) (hΔ : ∀ v, G.degree v ≤ 8) (hK : G.CliqueFree 5)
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
theorem Optimal.mark_closed (hU : Crit G 7 U) (hΔ : ∀ v, G.degree v ≤ 8) (hK : G.CliqueFree 5)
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
theorem Optimal.move_in_mark (hU : Crit G 7 U) (hΔ : ∀ v, G.degree v ≤ 8) (hK : G.CliqueFree 5)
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

/-- Every member of the mark has exactly five neighbours in `A`. -/
theorem Optimal.mark_five (hU : Crit G 7 U) (hΔ : ∀ v, G.degree v ≤ 8) (hK : G.CliqueFree 5)
    (ho : Optimal G U y A R) {p : V} (hp : p ∈ markSet G R y) : degIn G A p = 5 :=
  ((ho.move_in_mark hU hΔ hK hp).hole_degrees hU hΔ hK).1

/-- For every member `p` of the mark, `A + p` is not 4-colourable. -/
theorem Optimal.mark_not_colOn (hU : Crit G 7 U) (hΔ : ∀ v, G.degree v ≤ 8)
    (hK : G.CliqueFree 5) (ho : Optimal G U y A R) {p : V} (hp : p ∈ markSet G R y) :
    ¬ ColOn G (insert p A) 4 :=
  (ho.move_in_mark hU hΔ hK hp).1.not_colOn_left hU

end BK9.Eight
namespace BK9.Eight

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

open Classical in
/-- The vertices `v` of `J` with `J - v` `k`-colourable. -/
noncomputable def removable (G : SimpleGraph V) (J : Finset V) (k : ℕ) : Finset V :=
  J.filter fun v => ColOn G (J.erase v) k

open Classical in
/-- The *highs* of `J`: removable for four colours, with five neighbours in `J`. -/
noncomputable def highs (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V) : Finset V :=
  (removable G J 4).filter fun v => degIn G J v = 5

omit [DecidableRel G.Adj] in
theorem mem_removable {J : Finset V} {k : ℕ} {v : V} :
    v ∈ removable G J k ↔ v ∈ J ∧ ColOn G (J.erase v) k := by
  simp only [removable, mem_filter]

theorem mem_highs {J : Finset V} {v : V} :
    v ∈ highs G J ↔ v ∈ J ∧ ColOn G (J.erase v) 4 ∧ degIn G J v = 5 := by
  simp only [highs, mem_filter, mem_removable, and_assoc]
variable [Fintype V] {U A R : Finset V} {y : V}

/-- A witness lies in `A`. -/
theorem Optimal.witness_mem (hU : Crit G 7 U) (hΔ : ∀ v, G.degree v ≤ 8) (hK : G.CliqueFree 5)
    (ho : Optimal G U y A R) {p z u : V} (hz : z ∈ markSet G R y) (hzp : z ≠ p)
    (hu : Witness G U (markSet G R y) p u) : u ∈ A := by
  obtain ⟨huU, huQ, -, hadj⟩ := hu
  rw [← ho.1.union_insert_right] at huU
  rcases mem_union.mp huU with h | h
  · exact h
  · exact absurd (ho.mark_closed hU hΔ hK hz h (hadj z hz hzp).symm) huQ

/-- In a 4-colouring of `A`, a witness `u` against `p` does not
supply its colour uniquely to any `z ∈ Q - p`: some other neighbour of `z` in `A` has the colour
of `u`. -/
theorem Optimal.witness_repeats (hU : Crit G 7 U) (hΔ : ∀ v, G.degree v ≤ 8)
    (hK : G.CliqueFree 5) (ho : Optimal G U y A R) {p z u : V} (hp : p ∈ markSet G R y)
    (hz : z ∈ markSet G R y) (hzp : z ≠ p) (hu : Witness G U (markSet G R y) p u)
    {c : V → ℕ} (hc1 : ∀ x ∈ A, c x < 4) (hc2 : ∀ x ∈ A, ∀ w ∈ A, G.Adj x w → c x ≠ c w) :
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
  -- (a) at least three neighbours in `A`
  have h4 : 3 ≤ degIn G A u := by
    by_contra hlt
    have hcard : (insert (c u) ((anchors G A u).image c)).card < (range 4).card := by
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
    -- the four-colour side
    have hA' : ColOn G (insert z (A.erase u)) 4 := by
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

end BK9.Eight
open Finset

namespace BK9.Eight

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable [Fintype V] {U A R : Finset V} {y : V}

/-- All four colours occur on the five neighbours in `A` of each member of the mark. -/
theorem Optimal.image_mark (hU : Crit G 7 U) (hΔ : ∀ v, G.degree v ≤ 8) (hK : G.CliqueFree 5)
    (ho : Optimal G U y A R) {q : V} (hq : q ∈ markSet G R y) {c : V → ℕ}
    (hc1 : ∀ x ∈ A, c x < 4) (hc2 : ∀ x ∈ A, ∀ w ∈ A, G.Adj x w → c x ≠ c w) :
    (anchors G A q).image c = range 4 := by
  have hqA : q ∉ A := (ho.move_in_mark hU hΔ hK hq).1.notMem_left
  have := image_anchors_eq_range (G := G) (J := insert q A) (v := q) (c := c)
    (ho.mark_not_colOn hU hΔ hK hq)
    (by rw [erase_insert hqA]; exact hc1) (by rw [erase_insert hqA]; exact hc2)
  rwa [anchors_insert_self] at this

/-- **§2.2.**  Two distinct witnesses with a common neighbour `z` on the mark have the same
colour in every 4-colouring of `A`, and they are the only neighbours of `z` in `A` whose colour
is repeated at `z`. -/
theorem Optimal.witnesses_same (hU : Crit G 7 U) (hΔ : ∀ v, G.degree v ≤ 8)
    (hK : G.CliqueFree 5) (ho : Optimal G U y A R) {p p' z u v : V}
    (hp : p ∈ markSet G R y) (hp' : p' ∈ markSet G R y) (hz : z ∈ markSet G R y)
    (hzp : z ≠ p) (hzp' : z ≠ p') (hu : Witness G U (markSet G R y) p u)
    (hv : Witness G U (markSet G R y) p' v) (huv : u ≠ v) {c : V → ℕ}
    (hc1 : ∀ x ∈ A, c x < 4) (hc2 : ∀ x ∈ A, ∀ w ∈ A, G.Adj x w → c x ≠ c w) :
    c u = c v ∧ ¬ G.Adj u v ∧
      ∀ w ∈ anchors G A z, (∃ x ∈ anchors G A z, x ≠ w ∧ c x = c w) → w = u ∨ w = v := by
  have huA := ho.witness_mem hU hΔ hK hz hzp hu
  have hvA := ho.witness_mem hU hΔ hK hz hzp' hv
  have huN : u ∈ anchors G A z := mem_anchors.mpr ⟨huA, (hu.2.2.2 z hz hzp).symm⟩
  have hvN : v ∈ anchors G A z := mem_anchors.mpr ⟨hvA, (hv.2.2.2 z hz hzp').symm⟩
  have hru := ho.witness_repeats hU hΔ hK hp hz hzp hu hc1 hc2
  have hrv := ho.witness_repeats hU hΔ hK hp' hz hzp' hv hc1 hc2
  obtain ⟨h1, h2⟩ := repeat_unique (N := anchors G A z) (c := c) (k := 4)
    (ho.mark_five hU hΔ hK hz) (ho.image_mark hU hΔ hK hz hc1 hc2) huN hvN huv hru hrv
  exact ⟨h1, fun hadj => hc2 u huA v hvA hadj h1, h2⟩

/-- **§2.2.**  There are no three distinct witnesses on one mark. -/
theorem Optimal.witness_le_two (hU : Crit G 7 U) (hΔ : ∀ v, G.degree v ≤ 8)
    (hK : G.CliqueFree 5) (ho : Optimal G U y A R) {p₁ p₂ p₃ u₁ u₂ u₃ : V}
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

end BK9.Eight


namespace BK9.Eight
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

def Permitted (G : SimpleGraph V) (U Q : Finset V) (p : V) : Prop :=
  p ∈ Q ∧ ¬ ∃ u, Witness G U Q p u

variable [Fintype V] {U A R : Finset V} {y : V}
/-- **§2.2.**  Among any three members of the mark, one is permitted. -/
theorem Optimal.exists_permitted_three (hU : Crit G 7 U) (hΔ : ∀ v, G.degree v ≤ 8)
    (hK : G.CliqueFree 5) (ho : Optimal G U y A R) {X : Finset V} (hX : X ⊆ markSet G R y)
    (h3 : 3 ≤ X.card) : ∃ p ∈ X, Permitted G U (markSet G R y) p := by
  by_contra hno
  push Not at hno
  obtain ⟨p₁, p₂, p₃, h1, h2, h3, h12, h13, h23⟩ := two_lt_card_iff.mp h3
  obtain ⟨u₁, hu₁⟩ := not_not.mp (fun e => hno p₁ h1 ⟨hX h1,e⟩)
  obtain ⟨u₂, hu₂⟩ := not_not.mp (fun e => hno p₂ h2 ⟨hX h2,e⟩)
  obtain ⟨u₃, hu₃⟩ := not_not.mp (fun e => hno p₃ h3 ⟨hX h3,e⟩)
  exact ho.witness_le_two hU hΔ hK (hX h1) (hX h2) (hX h3) hu₁ hu₂ hu₃
    (hu₁.ne_of_ne hu₂ (hX h1) h12) (hu₁.ne_of_ne hu₃ (hX h1) h13)
    (hu₂.ne_of_ne hu₃ (hX h2) h23)

end BK9.Eight
