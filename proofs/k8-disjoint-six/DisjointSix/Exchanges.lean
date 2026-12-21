import DisjointSix.Gallai

/-! ## K6Free.States -/

section
/-!
# States of the K₆-free argument (v3 note A-021, §1)

`U` is a vertex set critical for eight colours.  A *state* is a hole `h ∈ U` and a partition of
`U - h` into a 5-colourable `A` and a 3-colourable `R`.  It is *optimal* if it minimises
`e(A) + e(R) - 2|A|` over all states (all holes).

Proved here, with no hypothesis beyond `Δ ≤ 9` and no `K₆`:

* `exists_optimal`: optimal states exist.
* `tight_clique`: the propagation step.  If the hole has exactly `k ≥ 3` neighbours on a side of
  palette size `k`, and no vertex that can be made the hole has more, then the hole lies in a
  `(k + 1)`-clique whose vertices have no other neighbour on that side.
* `Optimal.hole_degrees`: the hole has exactly six neighbours in `A` and three in `R`.
* `Optimal.mark`: the hole and its three neighbours in `R` form a `K₄`, isolated in `R + h`.
* `Optimal.removable_degree`: a vertex `v` of `J = A + h` with `J - v` 5-colourable has five or six
  neighbours in `J`; with six, `(v, J - v, R)` is again optimal (`Optimal.of_high`).
-/

open Finset

namespace BK9.K6Free

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Twice the cost `e(A) + e(R) - 2|A|` of the note. -/
def cost (G : SimpleGraph V) [DecidableRel G.Adj] (A R : Finset V) : ℤ :=
  (e2 G A : ℤ) + (e2 G R : ℤ) - 4 * (A.card : ℤ)

/-- A state: hole `h`, five-colourable `A`, three-colourable `R`, partitioning `U - h`. -/
def Feasible (G : SimpleGraph V) (U : Finset V) (h : V) (A R : Finset V) : Prop :=
  h ∈ U ∧ A ∪ R = U.erase h ∧ Disjoint A R ∧ ColOn G A 5 ∧ ColOn G R 3

/-- A state of minimum cost over all states of `U`. -/
def Optimal (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (h : V) (A R : Finset V) :
    Prop :=
  Feasible G U h A R ∧ ∀ h' A' R', Feasible G U h' A' R' → cost G A R ≤ cost G A' R'

theorem exists_optimal [Fintype V] {U : Finset V} (hU : Crit G 8 U) :
    ∃ h A R, Optimal G U h A R := by
  classical
  obtain ⟨h, hh⟩ := hU.nonempty
  obtain ⟨A, R, hAR, hdis, hA, hR⟩ := colOn_split (a := 5) (r := 3) (hU.2 h hh)
  let s : Finset (V × Finset V × Finset V) :=
    univ.filter fun t => Feasible G U t.1 t.2.1 t.2.2
  have hne : s.Nonempty := ⟨(h, A, R), mem_filter.mpr ⟨mem_univ _, hh, hAR, hdis, hA, hR⟩⟩
  obtain ⟨t, ht, hmin⟩ := exists_min_image s (fun t => cost G t.2.1 t.2.2) hne
  refine ⟨t.1, t.2.1, t.2.2, (mem_filter.mp ht).2, fun h' A' R' hf => ?_⟩
  exact hmin (h', A', R') (mem_filter.mpr ⟨mem_univ _, hf⟩)

/-! ### The propagation step -/

/-- **Propagation on a tight side.**  Suppose `J` is not `k`-colourable (`k ≥ 3`), `J - h` is, `h`
has exactly `k` neighbours in `J`, and every `v` with `J - v` `k`-colourable has at most `k`
neighbours in `J`.  Then `h` lies in a `(k + 1)`-clique `Q ⊆ J` all of whose vertices have exactly
`k` neighbours in `J`, so `Q` is a component of `G[J]`. -/
theorem tight_clique {k : ℕ} (hk : 3 ≤ k) {J : Finset V} {h : V} (hh : h ∈ J)
    (hJ : ¬ ColOn G J k) (hrem : ColOn G (J.erase h) k) (hdeg : degIn G J h = k)
    (hopt : ∀ v ∈ J, ColOn G (J.erase v) k → degIn G J v ≤ k) :
    ∃ Q ⊆ J, h ∈ Q ∧ G.IsNClique (k + 1) Q ∧ ∀ v ∈ Q, degIn G J v = k := by
  classical
  let Q : Finset V := J.filter fun v => ColOn G (J.erase v) k
  have hQJ : Q ⊆ J := filter_subset _ _
  have hQdeg : ∀ v ∈ Q, degIn G J v = k := by
    intro v hv
    obtain ⟨hvJ, hvc⟩ := mem_filter.mp hv
    refine le_antisymm (hopt v hvJ hvc) ?_
    by_contra hlt
    exact hJ (colOn_of_degIn_lt hvc (not_le.mp hlt))
  have hclosed : ∀ v ∈ Q, ∀ u ∈ J, G.Adj v u → u ∈ Q := by
    intro v hv u hu hvu
    obtain ⟨-, hvc⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hu, colOn_erase_of_adj hJ hvc (hQdeg v hv).le hu hvu⟩
  have hQnot : ¬ ColOn G Q k := by
    intro hQ
    have hrest : ColOn G (J \ Q) k := by
      refine hrem.mono ?_
      intro x hx
      obtain ⟨hxJ, hxQ⟩ := mem_sdiff.mp hx
      refine mem_erase.mpr ⟨?_, hxJ⟩
      rintro rfl
      exact hxQ (mem_filter.mpr ⟨hh, hrem⟩)
    have := colOn_union_of_no_edges hQ hrest
      (fun u hu v hv hvQ huv => hvQ (hclosed u hu v (mem_sdiff.mp hv).1 huv))
    rw [union_sdiff_of_subset hQJ] at this
    exact hJ this
  have hcrit : Crit G k Q :=
    ⟨hQnot, fun v hv => (mem_filter.mp hv).2.mono (erase_subset_erase v hQJ)⟩
  refine ⟨Q, hQJ, mem_filter.mpr ⟨hh, hrem⟩, ?_, hQdeg⟩
  exact hcrit.clique_of_degIn_le hk fun v hv => (degIn_mono hQJ v).trans (hQdeg v hv).le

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
theorem Feasible.not_colOn_left (hU : Crit G 8 U) (hf : Feasible G U h A R) :
    ¬ ColOn G (insert h A) 5 := fun hc =>
  hU.1 (hf.insert_left_union ▸ colOn_union_add hc hf.2.2.2.2)

omit [DecidableRel G.Adj] in
theorem Feasible.not_colOn_right (hU : Crit G 8 U) (hf : Feasible G U h A R) :
    ¬ ColOn G (insert h R) 3 := fun hc =>
  hU.1 (hf.union_insert_right ▸ colOn_union_add hf.2.2.2.1 hc)

theorem Feasible.five_le (hU : Crit G 8 U) (hf : Feasible G U h A R) : 5 ≤ degIn G A h := by
  by_contra hlt
  refine hf.not_colOn_left hU (colOn_of_degIn_lt (v := h) ?_ ?_)
  · rw [erase_insert hf.notMem_left]
    exact hf.2.2.2.1
  · rw [degIn_insert_self]
    exact not_le.mp hlt

theorem Feasible.three_le (hU : Crit G 8 U) (hf : Feasible G U h A R) : 3 ≤ degIn G R h := by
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
/-- Moving the hole inside `J = A + h`: if `J - v` is 5-colourable then `(v, J - v, R)` is a
state. -/
theorem Feasible.move_left (hf : Feasible G U h A R) {v : V} (hv : v ∈ insert h A)
    (hc : ColOn G ((insert h A).erase v) 5) : Feasible G U v ((insert h A).erase v) R := by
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
    (hc : ColOn G ((insert h A).erase v) 5) : degIn G (insert h A) v ≤ degIn G A h := by
  have := ho.2 _ _ _ (ho.1.move_left hv hc)
  rw [cost_move_left ho.1 hv] at this
  omega

theorem Optimal.degIn_right_le (ho : Optimal G U h A R) {v : V} (hv : v ∈ insert h R)
    (hc : ColOn G ((insert h R).erase v) 3) : degIn G (insert h R) v ≤ degIn G R h := by
  have := ho.2 _ _ _ (ho.1.move_right hv hc)
  rw [cost_move_right ho.1 hv] at this
  omega

variable [Fintype V]

/-- **A-021 §1, first paragraph.**  At an optimal state of a graph with `Δ ≤ 9` and no `K₆`, the
hole has exactly six neighbours in `A` and three in `R`. -/
theorem Optimal.hole_degrees (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9)
    (hK : G.CliqueFree 6) (ho : Optimal G U h A R) :
    degIn G A h = 6 ∧ degIn G R h = 3 := by
  have h5 := ho.1.five_le hU
  have h3 := ho.1.three_le hU
  have hsum := (ho.1.degIn_add_le).trans (hΔ h)
  have h6 : degIn G A h ≠ 5 := by
    intro heq
    obtain ⟨Q, -, -, hQ, -⟩ := tight_clique (k := 5) (by norm_num) (mem_insert_self h A)
      (ho.1.not_colOn_left hU)
      (by rw [erase_insert ho.1.notMem_left]; exact ho.1.2.2.2.1)
      (by rw [degIn_insert_self]; exact heq)
      (fun v hv hc => heq ▸ ho.degIn_left_le hv hc)
    exact hK Q hQ
  omega

/-- **A-021 §1, the mark.**  The hole lies in a four-clique `Q ⊆ R + h` whose vertices have no
further neighbour in `R + h`: the three neighbours of the hole in `R` form a triangle component
of `G[R]`. -/
theorem Optimal.mark (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 6)
    (ho : Optimal G U h A R) :
    ∃ Q ⊆ insert h R, h ∈ Q ∧ G.IsNClique 4 Q ∧ ∀ v ∈ Q, degIn G (insert h R) v = 3 := by
  have hd := (ho.hole_degrees hU hΔ hK).2
  exact tight_clique (k := 3) le_rfl (mem_insert_self h R) (ho.1.not_colOn_right hU)
    (by rw [erase_insert ho.1.notMem_right]; exact ho.1.2.2.2.2)
    (by rw [degIn_insert_self]; exact hd)
    (fun v hv hc => hd ▸ ho.degIn_right_le hv hc)

/-- **A-021 §1, removable vertices.**  With `J = A + h`: if `J - v` is 5-colourable then `v` has
five or six neighbours in `J`. -/
theorem Optimal.removable_degree (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9)
    (hK : G.CliqueFree 6) (ho : Optimal G U h A R) {v : V} (hv : v ∈ insert h A)
    (hc : ColOn G ((insert h A).erase v) 5) :
    degIn G (insert h A) v = 5 ∨ degIn G (insert h A) v = 6 := by
  have h1 := ho.degIn_left_le hv hc
  rw [(ho.hole_degrees hU hΔ hK).1] at h1
  have h2 : 5 ≤ degIn G (insert h A) v := by
    by_contra hlt
    exact ho.1.not_colOn_left hU (colOn_of_degIn_lt hc (not_le.mp hlt))
  omega

/-- A removable vertex of `J = A + h` with six neighbours in `J` (a *high*) is the hole of an
optimal state with the same `R`. -/
theorem Optimal.of_high (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 6)
    (ho : Optimal G U h A R) {v : V} (hv : v ∈ insert h A)
    (hc : ColOn G ((insert h A).erase v) 5) (h6 : degIn G (insert h A) v = 6) :
    Optimal G U v ((insert h A).erase v) R := by
  refine ⟨ho.1.move_left hv hc, fun h' A' R' hf => ?_⟩
  have := ho.2 h' A' R' hf
  rw [cost_move_left ho.1 hv, (ho.hole_degrees hU hΔ hK).1, h6]
  push_cast
  omega

end Optimal

end BK9.K6Free

end

/-! ## K6Free.Marks -/

section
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

end

/-! ## K6Free.Witness -/

section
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

end

/-! ## K6Free.Repeats -/

section
/-!
# Repeated colours at the mark, and at most two witnesses (v3 note A-021, §2)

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

/-- **A-021 §2.**  Two distinct witnesses with a common neighbour `z` on the mark have the same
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

/-- **A-021 §2.**  There are no three distinct witnesses on one mark. -/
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

end

/-! ## K6Free.TwoWitnesses -/

section
/-!
# Two witnesses against distinct members of the mark (v3 note A-021, §2, third paragraph)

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

/-- **A-021 §2.**  With witnesses against two distinct members, each witness has at least four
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

/-- **A-021 §2.**  With witnesses `u` against `p` and `v` against `q ≠ p`, the witness `v` has at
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

/-- **A-021 §2.**  With witnesses against two distinct members, each has exactly two neighbours in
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

end

/-! ## K6Free.PathSwap -/

section
/-!
# The extra option (v3 note A-021, §2, fourth paragraph)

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

/-- **A-021 §2, the extra option.**  A common neighbour of the mark does not see both witnesses. -/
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

end
