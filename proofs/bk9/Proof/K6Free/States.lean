import K6Free.Colouring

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
