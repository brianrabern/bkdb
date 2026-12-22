import BK9.GallaiForest

/-!
# Colouring lemmas used by the K₆-free chain (v3 note A-021)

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
