import BK9.Critical

/-!
# The descent and one exchange

`I` is a maximum independent set of a graph `G` with `Δ ≤ 9` that is not 8-colourable.  A
*descendant* is a set `H` disjoint from `I` with `Crit G 7 H`.

Sources: the main reduction in `findings/01-where-it-stands.md` (steps 1 and 3), and
`findings/10-descendant-exchange.md`, §§1 and 3.

Hitting every `K₈` with `I` is only needed to make `H` free of `K₈`; that clause is `Crit`-free
and is recorded separately as `cliqueFree_of_hits`.
-/

open Finset

namespace BK9

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `J` is an independent set. -/
def Indep (G : SimpleGraph V) (J : Finset V) : Prop := ∀ a ∈ J, ∀ b ∈ J, ¬ G.Adj a b

/-- `J` is an independent set of maximum size. -/
structure MaxIndep (G : SimpleGraph V) (J : Finset V) : Prop where
  indep : Indep G J
  maximum : ∀ K, Indep G K → K.card ≤ J.card

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem exists_maxIndep [Fintype V] (G : SimpleGraph V) : ∃ J, MaxIndep G J := by
  classical
  obtain ⟨J, hJ, hmax⟩ := (univ.filter fun J : Finset V => Indep G J).exists_max_image card
    ⟨∅, mem_filter.mpr ⟨mem_univ _, fun a ha => absurd ha (notMem_empty a)⟩⟩
  exact ⟨J, (mem_filter.mp hJ).2, fun K hK => hmax K (mem_filter.mpr ⟨mem_univ K, hK⟩)⟩

omit [DecidableRel G.Adj] in
theorem Indep.insert_of {J : Finset V} (hJ : Indep G J) {v : V} (hv : ∀ u ∈ J, ¬ G.Adj v u) :
    Indep G (insert v J) := by
  intro a ha b hb hab
  rcases mem_insert.mp ha with h1 | h1 <;> rcases mem_insert.mp hb with h2 | h2
  · exact hab.ne (h1.trans h2.symm)
  · exact hv b h2 (h1 ▸ hab)
  · exact hv a h1 (h2 ▸ hab.symm)
  · exact hJ a h1 b h2 hab

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem Indep.mono {J K : Finset V} (hJ : Indep G J) (h : K ⊆ J) : Indep G K :=
  fun a ha b hb => hJ a (h ha) b (h hb)

/-- Every vertex outside a maximum independent set has a neighbour in it. -/
theorem MaxIndep.one_le {I : Finset V} (hI : MaxIndep G I) {v : V} (hv : v ∉ I) :
    1 ≤ degIn G I v := by
  by_contra hlt
  have hno : ∀ u ∈ I, ¬ G.Adj v u := fun u hu h =>
    hlt (degIn_pos_iff.mpr ⟨u, hu, h⟩)
  have := hI.maximum _ (hI.indep.insert_of hno)
  rw [card_insert_of_notMem hv] at this
  omega

omit [DecidableRel G.Adj] in
/-- A colouring of the complement of an independent set extends with one more colour. -/
theorem colOn_succ_of_compl {I D : Finset V} (hI : Indep G I) {k : ℕ} (h : ColOn G (D \ I) k) :
    ColOn G D (k + 1) := by
  obtain ⟨c, hk, hc⟩ := h
  refine ⟨fun v => if v ∈ I then k else c v, ?_, ?_⟩
  · intro v hv
    by_cases h : v ∈ I
    · simp [h]
    · simp only [h, ite_false]
      exact (hk v (mem_sdiff.mpr ⟨hv, h⟩)).trans (Nat.lt_succ_self k)
  · intro u hu v hv huv
    by_cases h1 : u ∈ I <;> by_cases h2 : v ∈ I <;> simp only [h1, h2, ite_true, ite_false]
    · exact absurd huv (hI u h1 v h2)
    · exact (hk v (mem_sdiff.mpr ⟨hv, h2⟩)).ne'
    · exact (hk u (mem_sdiff.mpr ⟨hu, h1⟩)).ne
    · exact hc u (mem_sdiff.mpr ⟨hu, h1⟩) v (mem_sdiff.mpr ⟨hv, h2⟩) huv

omit [DecidableRel G.Adj] in
/-- **Descendants exist**: if `G` is not 8-colourable, the complement of any independent set
contains a set `H` with `Crit G 7 H`. -/
theorem exists_descendant [Fintype V] (hG : ¬ G.Colorable 8) {I : Finset V} (hI : Indep G I) :
    ∃ H ⊆ univ \ I, Crit G 7 H := by
  refine exists_crit _ fun h => hG ?_
  rw [← colOn_univ_iff]
  exact colOn_succ_of_compl hI h

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- If `I` meets every 8-clique, a set missing `I` contains no 8-clique. -/
theorem cliqueFree_of_hits {I H : Finset V} (hits : ∀ K, G.IsNClique 8 K → ∃ v ∈ K, v ∈ I)
    (hH : Disjoint H I) : ∀ K ⊆ H, ¬ G.IsNClique 8 K := by
  intro K hK hcl
  obtain ⟨v, hv, hvI⟩ := hits K hcl
  exact Finset.disjoint_left.mp hH (hK hv) hvI

/-! ### Degrees in a descendant -/

section Degrees

variable [Fintype V] {I W : Finset V}

/-- The descendant left when `I` is selected and `W` is the remainder. -/
def rest (I W : Finset V) : Finset V := univ \ (I ∪ W)

@[simp] theorem mem_rest {v : V} : v ∈ rest I W ↔ v ∉ I ∧ v ∉ W := by
  simp [rest]

/-- `deg_G v` splits over `I`, `W` and the descendant. -/
theorem degree_split (hIW : Disjoint I W) (v : V) :
    G.degree v = degIn G I v + degIn G W v + degIn G (rest I W) v := by
  have h : Disjoint (I ∪ W) (rest I W) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [mem_rest] at hx'
    rcases mem_union.mp hx with h | h
    · exact hx'.1 h
    · exact hx'.2 h
  have hu : (I ∪ W) ∪ rest I W = univ := by
    ext x
    simp only [mem_union, mem_rest, mem_univ, iff_true]
    tauto
  rw [← degIn_univ, ← hu, degIn_union h, degIn_union hIW]

/-- In a descendant `H` every vertex has degree 7 or 8; one of degree 8 has degree 9 in `G`,
exactly one neighbour in `I`, and none in the remainder `W`; one of degree 7 has at most two
neighbours in `I`. -/
theorem descendant_degrees (hdeg : ∀ v, G.degree v ≤ 9) (hI : MaxIndep G I) (hIW : Disjoint I W)
    (hH : Crit G 7 (rest I W)) {v : V} (hv : v ∈ rest I W) :
    (degIn G (rest I W) v = 7 ∧ degIn G I v ≤ 2) ∨
    (degIn G (rest I W) v = 8 ∧ G.degree v = 9 ∧ degIn G I v = 1 ∧ degIn G W v = 0) := by
  have h1 := hH.le_degIn hv
  have h2 := hI.one_le (mem_rest.mp hv).1
  have h3 := degree_split (G := G) hIW v
  have h4 := hdeg v
  omega

end Degrees

/-! ### One exchange -/

/-- Replacing `y` by `h`. -/
def exch (I : Finset V) (y h : V) : Finset V := insert h (I.erase y)

theorem card_exch {I : Finset V} {y h : V} (hy : y ∈ I) (hh : h ∉ I) :
    (exch I y h).card = I.card := by
  rw [exch, card_insert_of_notMem (fun t => hh (mem_erase.mp t).2), card_erase_of_mem hy]
  have := card_pos.mpr ⟨y, hy⟩
  omega

/-- A vertex whose only neighbour in `I` is `y` can replace `y`; the result is again a maximum
independent set. -/
theorem MaxIndep.exch {I : Finset V} (hI : MaxIndep G I) {y h : V} (hh : h ∉ I)
    (hy : anchors G I h = {y}) : MaxIndep G (exch I y h) := by
  have hyI : y ∈ I := (mem_anchors.mp (by rw [hy]; exact mem_singleton_self y)).1
  refine ⟨(hI.indep.mono (erase_subset _ _)).insert_of ?_, ?_⟩
  · intro u hu huh
    have : u ∈ anchors G I h := mem_anchors.mpr ⟨(mem_erase.mp hu).2, huh⟩
    rw [hy, mem_singleton] at this
    exact (mem_erase.mp hu).1 this
  · intro K hK
    rw [card_exch hyI hh]
    exact hI.maximum K hK

/-- How the number of selected neighbours changes in an exchange. -/
theorem degIn_exch {I : Finset V} {y h : V} (hy : y ∈ I) (hh : h ∉ I) (v : V) :
    degIn G (exch I y h) v + (if G.Adj v y then 1 else 0) =
      degIn G I v + (if G.Adj v h then 1 else 0) := by
  have h1 : degIn G I v = degIn G (I.erase y) v + (if G.Adj v y then 1 else 0) := by
    unfold degIn anchors
    by_cases hadj : G.Adj v y
    · rw [filter_erase, card_erase_of_mem (mem_filter.mpr ⟨hy, hadj⟩)]
      have := card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, hadj⟩⟩
      simp only [hadj, ite_true]
      omega
    · rw [filter_erase, erase_eq_of_notMem (fun t => hadj (mem_filter.mp t).2)]
      simp [hadj]
  have h2 : degIn G (exch I y h) v = degIn G (I.erase y) v + (if G.Adj v h then 1 else 0) := by
    unfold degIn anchors BK9.exch
    rw [filter_insert]
    by_cases hadj : G.Adj v h
    · rw [ite_eq_left hadj, card_insert_of_notMem
        (fun t => hh (mem_erase.mp (mem_filter.mp t).1).2)]
      simp [hadj]
    · simp [hadj]
  omega

end BK9
