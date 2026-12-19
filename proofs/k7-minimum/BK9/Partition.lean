import BK9.Brooks

/-!
# Colouring lemmas used by the K₆-free theorem

Elementary facts about `ColOn` and `degIn`:

* `colOn_union_add`, `colOn_split`: a set is `(a + r)`-colourable iff it splits into an
  `a`-colourable and an `r`-colourable part.
* `colOn_union_of_no_edges`: gluing two colourings with no edge between the parts.
* `colOn_of_degIn_lt`: a vertex with fewer than `k` neighbours can be added.
* `colOn_erase_of_adj`: **trading the hole**.  If `J` is not `k`-colourable, `J - v` is, and `v` has
  at most `k` neighbours in `J`, then `J - u` is `k`-colourable for every neighbour `u` of `v`.
* `e2`, `e2_insert`, `e2_erase`: twice the number of edges inside a set.
-/

open Finset

namespace BK9.K6Free

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Splitting and joining palettes -/

omit [DecidableRel G.Adj] in
theorem colOn_union_add {A R : Finset V} {a r : ℕ} (hA : ColOn G A a) (hR : ColOn G R r) :
    ColOn G (A ∪ R) (a + r) := by
  obtain ⟨cA, hA1, hA2⟩ := hA
  obtain ⟨cR, hR1, hR2⟩ := hR
  refine ⟨fun v => if v ∈ A then cA v else a + cR v, ?_, ?_⟩
  · intro v hv
    by_cases h : v ∈ A
    · simp only [h, ite_true]
      have := hA1 v h
      omega
    · simp only [h, ite_false]
      have := hR1 v ((mem_union.mp hv).resolve_left h)
      omega
  · intro u hu v hv huv
    by_cases h1 : u ∈ A <;> by_cases h2 : v ∈ A <;> simp only [h1, h2, ite_true, ite_false]
    · exact hA2 u h1 v h2 huv
    · have := hA1 u h1
      omega
    · have := hA1 v h2
      omega
    · have := hR2 u ((mem_union.mp hu).resolve_left h1) v ((mem_union.mp hv).resolve_left h2) huv
      omega

omit [DecidableRel G.Adj] in
theorem colOn_split {S : Finset V} {a r : ℕ} (h : ColOn G S (a + r)) :
    ∃ A R, A ∪ R = S ∧ Disjoint A R ∧ ColOn G A a ∧ ColOn G R r := by
  obtain ⟨c, h1, h2⟩ := h
  refine ⟨S.filter (fun v => c v < a), S.filter (fun v => ¬ c v < a), ?_, ?_, ?_, ?_⟩
  · ext v
    simp only [mem_union, mem_filter]
    tauto
  · rw [disjoint_left]
    intro v hv hv'
    exact (mem_filter.mp hv').2 (mem_filter.mp hv).2
  · exact ⟨c, fun v hv => (mem_filter.mp hv).2,
      fun u hu v hv => h2 u (mem_filter.mp hu).1 v (mem_filter.mp hv).1⟩
  · refine ⟨fun v => c v - a, ?_, ?_⟩
    · intro v hv
      have := h1 v (mem_filter.mp hv).1
      have := (mem_filter.mp hv).2
      show c v - a < r
      omega
    · intro u hu v hv huv
      have := h2 u (mem_filter.mp hu).1 v (mem_filter.mp hv).1 huv
      have := (mem_filter.mp hu).2
      have := (mem_filter.mp hv).2
      show c u - a ≠ c v - a
      omega

omit [DecidableRel G.Adj] in
/-- Two colourings glue when no edge joins `S` to `T \ S`. -/
theorem colOn_union_of_no_edges {S T : Finset V} {k : ℕ} (hS : ColOn G S k) (hT : ColOn G T k)
    (hno : ∀ u ∈ S, ∀ v ∈ T, v ∉ S → ¬ G.Adj u v) : ColOn G (S ∪ T) k := by
  obtain ⟨cS, hS1, hS2⟩ := hS
  obtain ⟨cT, hT1, hT2⟩ := hT
  refine ⟨fun v => if v ∈ S then cS v else cT v, ?_, ?_⟩
  · intro v hv
    by_cases h : v ∈ S
    · simp only [h, ite_true]
      exact hS1 v h
    · simp only [h, ite_false]
      exact hT1 v ((mem_union.mp hv).resolve_left h)
  · intro u hu v hv huv
    by_cases h1 : u ∈ S <;> by_cases h2 : v ∈ S <;> simp only [h1, h2, ite_true, ite_false]
    · exact hS2 u h1 v h2 huv
    · exact absurd huv (hno u h1 v ((mem_union.mp hv).resolve_left h2) h2)
    · exact absurd huv.symm (hno v h2 u ((mem_union.mp hu).resolve_left h1) h1)
    · exact hT2 u ((mem_union.mp hu).resolve_left h1) v ((mem_union.mp hv).resolve_left h2) huv

/-! ### Adding and trading one vertex -/

theorem mem_erase_of_mem_anchors {J : Finset V} {v x : V} (hx : x ∈ anchors G J v) :
    x ∈ J.erase v :=
  mem_erase.mpr ⟨(G.ne_of_adj (mem_anchors.mp hx).2).symm, (mem_anchors.mp hx).1⟩

/-- A colouring of `J - v` together with a colour not seen at `v` colours `J`. -/
theorem colOn_of_free {J : Finset V} {k : ℕ} {v : V} {c : V → ℕ}
    (hc1 : ∀ x ∈ J.erase v, c x < k)
    (hc2 : ∀ x ∈ J.erase v, ∀ y ∈ J.erase v, G.Adj x y → c x ≠ c y)
    {a : ℕ} (ha : a < k) (hfree : ∀ u ∈ anchors G J v, c u ≠ a) : ColOn G J k := by
  refine ⟨Function.update c v a, ?_, ?_⟩
  · intro x hx
    by_cases h : x = v
    · subst h
      simpa using ha
    · rw [Function.update_of_ne h]
      exact hc1 x (mem_erase.mpr ⟨h, hx⟩)
  · intro x hx y hy hxy
    by_cases h1 : x = v
    · subst h1
      have h2 : y ≠ x := (G.ne_of_adj hxy).symm
      rw [Function.update_self, Function.update_of_ne h2]
      exact (hfree y (mem_anchors.mpr ⟨hy, hxy⟩)).symm
    · by_cases h2 : y = v
      · subst h2
        rw [Function.update_self, Function.update_of_ne h1]
        exact hfree x (mem_anchors.mpr ⟨hx, hxy.symm⟩)
      · rw [Function.update_of_ne h1, Function.update_of_ne h2]
        exact hc2 x (mem_erase.mpr ⟨h1, hx⟩) y (mem_erase.mpr ⟨h2, hy⟩) hxy

/-- A vertex with fewer than `k` neighbours in `J` can be added to a `k`-colouring of `J - v`. -/
theorem colOn_of_degIn_lt {J : Finset V} {k : ℕ} {v : V} (hc : ColOn G (J.erase v) k)
    (hd : degIn G J v < k) : ColOn G J k := by
  obtain ⟨c, hc1, hc2⟩ := hc
  have hlt : ((anchors G J v).image c).card < (range k).card := by
    rw [card_range]
    exact lt_of_le_of_lt card_image_le hd
  obtain ⟨a, ha, hna⟩ := exists_notMem_of_card hlt
  exact colOn_of_free hc1 hc2 (mem_range.mp ha)
    (fun u hu h => hna (mem_image.mpr ⟨u, hu, h⟩))

/-- **Trading the hole.**  If `J` is not `k`-colourable, `J - v` is, and `v` has at most `k`
neighbours in `J`, then each neighbour `u` of `v` supplies its colour uniquely, so `J - u` is
`k`-colourable. -/
theorem colOn_erase_of_adj {J : Finset V} {k : ℕ} {v u : V} (hJ : ¬ ColOn G J k)
    (hc : ColOn G (J.erase v) k) (hd : degIn G J v ≤ k) (hu : u ∈ J) (huv : G.Adj v u) :
    ColOn G (J.erase u) k := by
  obtain ⟨c, hc1, hc2⟩ := hc
  have hsub : (anchors G J v).image c ⊆ range k := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (hc1 x (mem_erase_of_mem_anchors hx))
  have himg : (anchors G J v).image c = range k := by
    by_contra hne
    have hlt : ((anchors G J v).image c).card < (range k).card :=
      card_lt_card (ssubset_of_subset_of_ne hsub hne)
    obtain ⟨a, ha, hna⟩ := exists_notMem_of_card hlt
    exact hJ (colOn_of_free hc1 hc2 (mem_range.mp ha)
      (fun x hx h => hna (mem_image.mpr ⟨x, hx, h⟩)))
  have hinj : Set.InjOn c (anchors G J v) := by
    apply card_image_iff.mp
    have h1 : ((anchors G J v).image c).card = k := by rw [himg, card_range]
    have h2 : ((anchors G J v).image c).card ≤ (anchors G J v).card := card_image_le
    have h3 : (anchors G J v).card ≤ k := hd
    omega
  have huN : u ∈ anchors G J v := mem_anchors.mpr ⟨hu, huv⟩
  have huv' : u ≠ v := (G.ne_of_adj huv).symm
  refine ⟨Function.update c v (c u), ?_, ?_⟩
  · intro x hx
    by_cases h : x = v
    · subst h
      rw [Function.update_self]
      exact hc1 u (mem_erase.mpr ⟨huv', hu⟩)
    · rw [Function.update_of_ne h]
      exact hc1 x (mem_erase.mpr ⟨h, (mem_erase.mp hx).2⟩)
  · intro x hx y hy hxy
    have hxJ := (mem_erase.mp hx).2
    have hyJ := (mem_erase.mp hy).2
    by_cases h1 : x = v
    · subst h1
      have h2 : y ≠ x := (G.ne_of_adj hxy).symm
      rw [Function.update_self, Function.update_of_ne h2]
      intro heq
      exact (mem_erase.mp hy).1 (hinj (mem_anchors.mpr ⟨hyJ, hxy⟩) huN heq.symm)
    · by_cases h2 : y = v
      · subst h2
        rw [Function.update_self, Function.update_of_ne h1]
        intro heq
        exact (mem_erase.mp hx).1 (hinj (mem_anchors.mpr ⟨hxJ, hxy.symm⟩) huN heq)
      · rw [Function.update_of_ne h1, Function.update_of_ne h2]
        exact hc2 x (mem_erase.mpr ⟨h1, hxJ⟩) y (mem_erase.mpr ⟨h2, hyJ⟩) hxy

/-! ### Degrees and edge counts under insertion and deletion -/

theorem degIn_insert_self {S : Finset V} {v : V} : degIn G (insert v S) v = degIn G S v := by
  unfold degIn anchors
  rw [filter_insert]
  simp

theorem degIn_erase_self {S : Finset V} {v : V} : degIn G (S.erase v) v = degIn G S v := by
  unfold degIn anchors
  congr 1
  ext u
  simp only [mem_filter, mem_erase]
  constructor
  · rintro ⟨⟨-, h1⟩, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨(G.ne_of_adj h2).symm, h1⟩, h2⟩

theorem degIn_insert_of_notMem {S : Finset V} {v x : V} (hv : v ∉ S) :
    degIn G (insert v S) x = degIn G S x + if G.Adj x v then 1 else 0 := by
  unfold degIn anchors
  rw [filter_insert]
  by_cases h : G.Adj x v
  · simp only [h, ite_true]
    rw [card_insert_of_notMem (fun h' => hv (mem_filter.mp h').1)]
  · simp only [h, ite_false, add_zero]

/-- Twice the number of edges of `G[S]`. -/
def e2 (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ := ∑ x ∈ S, degIn G S x

theorem e2_insert {S : Finset V} {v : V} (hv : v ∉ S) :
    e2 G (insert v S) = e2 G S + 2 * degIn G S v := by
  unfold e2
  rw [sum_insert hv, degIn_insert_self]
  have h1 : ∑ x ∈ S, degIn G (insert v S) x
      = ∑ x ∈ S, degIn G S x + ∑ x ∈ S, (if G.Adj x v then 1 else 0) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => degIn_insert_of_notMem hv
  have h2 : ∑ x ∈ S, (if G.Adj x v then 1 else 0) = degIn G S v := by
    rw [← card_filter]
    unfold degIn anchors
    congr 1
    exact filter_congr fun x _ => G.adj_comm x v
  rw [h1, h2]
  ring

theorem e2_erase {J : Finset V} {v : V} (hv : v ∈ J) :
    e2 G (J.erase v) + 2 * degIn G J v = e2 G J := by
  have h := e2_insert (G := G) (notMem_erase v J)
  rw [insert_erase hv, degIn_erase_self] at h
  omega

end BK9.K6Free

/-!
# States of the K₆-free argument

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

/-- Twice the cost `e(A) + e(R) - 2|A|` of the proof. -/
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

/-- At an optimal state of a graph with `Δ ≤ 9` and no `K₆`, the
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

/-- **§2.1, the mark.**  The hole lies in a four-clique `Q ⊆ R + h` whose vertices have no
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

/-- **§2.1, removable vertices.**  With `J = A + h`: if `J - v` is 5-colourable then `v` has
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

/-!
# The mark at the hole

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

/-! ## Two sufficient conditions

The graph form of the matching lemma and the reference state are proved separately.
The root module combines them to give the eight-colouring theorem.
-/

open Finset

namespace BK9.K6Free

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

open Classical in
/-- The vertices `v` of `J` with `J - v` `k`-colourable. -/
noncomputable def removable (G : SimpleGraph V) (J : Finset V) (k : ℕ) : Finset V :=
  J.filter fun v => ColOn G (J.erase v) k

open Classical in
/-- The *highs* of `J`: removable for five colours, with six neighbours in `J`. -/
noncomputable def highs (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V) : Finset V :=
  (removable G J 5).filter fun v => degIn G J v = 6

omit [DecidableRel G.Adj] in
theorem mem_removable {J : Finset V} {k : ℕ} {v : V} :
    v ∈ removable G J k ↔ v ∈ J ∧ ColOn G (J.erase v) k := by
  simp only [removable, mem_filter]

theorem mem_highs {J : Finset V} {v : V} :
    v ∈ highs G J ↔ v ∈ J ∧ ColOn G (J.erase v) 5 ∧ degIn G J v = 6 := by
  simp only [highs, mem_filter, mem_removable, and_assoc]

/-- **Matching lemma for graphs**.  If `G[J]` is
not 5-colourable, some vertex is removable, every removable vertex has at most six neighbours in
`J`, and the removable vertices with six neighbours induce a graph of maximum degree at most one,
then `G[J]` contains a `K₆`. -/
def MatchingTheorem (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ J : Finset V, ¬ ColOn G J 5 → (removable G J 5).Nonempty →
    (∀ v ∈ removable G J 5, degIn G J v ≤ 6) →
    (∀ v ∈ highs G J, degIn G (highs G J) v ≤ 1) → ∃ Q ⊆ J, G.IsNClique 6 Q

/-- **Reference state**.  For every 8-critical set
that has an optimal state there is an optimal state at which the highs induce a graph of maximum
degree at most one. -/
def ReferenceState (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ U : Finset V, Crit G 8 U → (∃ h A R, Optimal G U h A R) →
    ∃ h A R, Optimal G U h A R ∧
      ∀ v ∈ highs G (insert h A), degIn G (highs G (insert h A)) v ≤ 1

variable [Fintype V] {U A R : Finset V} {h : V}

/-- **§2.1, last step.**  Given the matching theorem, at every optimal state some high has at
least two high neighbours. -/
theorem Optimal.exists_high_two (hM : MatchingTheorem G) (hU : Crit G 8 U)
    (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 6) (ho : Optimal G U h A R) :
    ∃ y ∈ highs G (insert h A), 2 ≤ degIn G (highs G (insert h A)) y := by
  by_contra hno
  push Not at hno
  obtain ⟨Q, -, hQ⟩ := hM (insert h A) (ho.1.not_colOn_left hU)
    ⟨h, mem_removable.mpr ⟨mem_insert_self h A, by
      rw [erase_insert ho.1.notMem_left]; exact ho.1.2.2.2.1⟩⟩
    (fun v hv => by
      obtain ⟨hvJ, hvc⟩ := mem_removable.mp hv
      rcases ho.removable_degree hU hΔ hK hvJ hvc with h5 | h6 <;> omega)
    (fun v hv => by have := hno v hv; omega)
  exact hK Q hQ

/-- A high of an optimal state is the hole of an optimal state with the same `R`, so it has its
own mark there. -/
theorem Optimal.high_mark (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 6)
    (ho : Optimal G U h A R) {y : V} (hy : y ∈ highs G (insert h A)) :
    Optimal G U y ((insert h A).erase y) R ∧
      ∃ Q ⊆ insert y R, y ∈ Q ∧ G.IsNClique 4 Q ∧ ∀ v ∈ Q, degIn G (insert y R) v = 3 := by
  obtain ⟨hyJ, hyc, hy6⟩ := mem_highs.mp hy
  have ho' := ho.of_high hU hΔ hK hyJ hyc hy6
  exact ⟨ho', ho'.mark hU hΔ hK⟩

/-- **Reduction to the matching lemma and reference state.**  A finite graph with maximum
degree at most nine and no `K₆` is 8-colourable, *provided* the matching theorem and the
reference-state argument (§§2.2–2.4) hold for it. -/
theorem k6free_colorable (hM : MatchingTheorem G) (hRef : ReferenceState G)
    (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 6) : G.Colorable 8 := by
  rw [← colOn_univ_iff]
  by_contra hno
  obtain ⟨U, -, hU⟩ := exists_crit univ hno
  obtain ⟨h, A, R, ho, hmax⟩ := hRef U hU (exists_optimal hU)
  obtain ⟨y, hy, h2⟩ := ho.exists_high_two hM hU hΔ hK
  have := hmax y hy
  omega

end BK9.K6Free
