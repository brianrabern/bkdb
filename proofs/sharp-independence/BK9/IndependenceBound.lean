import BK9.BigCliques

/-!
# Theorem A: `α ≥ n / (Δ - 1)` when `Δ ≥ 9` and there is no `K_Δ`

Source: `sharp-independence.tex`, §§3–5 (Lemmas 6–8 and the count).

`independence_bound`: if `m ≥ 8`, the maximum degree is at most `m + 1` and there is no `K_{m+1}`,
some independent set `J` has `n ≤ m |J|`.  `Counterexample.card_le` is Corollary B: a
counterexample to BK at `Δ = 9` has at most `8 α` vertices.  Nothing is quoted.
-/

open Finset

namespace BK9

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : ℕ}

open Classical in
/-- The vertices lying in big cliques. -/
noncomputable def bigV (G : SimpleGraph V) (m : ℕ) : Finset V :=
  univ.filter fun v => ∃ Z, Big G m Z ∧ v ∈ Z

omit [DecidableRel G.Adj] in
theorem mem_bigV {v : V} : v ∈ bigV G m ↔ ∃ Z, Big G m Z ∧ v ∈ Z := by simp [bigV]

/-- The admissible families `𝓡` of §3, condition (*). -/
def Adm (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) (A : Finset V) (R : Finset (Finset V)) :
    Prop :=
  (∀ Z ∈ R, Big G m Z) ∧ (∀ Z ∈ R, ∃ u ∈ Z, u ∈ A) ∧
    ∀ Z ∈ R, m - 1 ≤ (Z.filter fun z => ∀ u ∈ A \ cup R, ¬ G.Adj z u).card

/-- The extremal choice of §3. -/
structure Choice (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) (A : Finset V)
    (R : Finset (Finset V)) : Prop where
  hG : MinFail G m
  hA : MaxIndep G A
  c1 : ∀ J, MaxIndep G J → (J \ bigV G m).card ≤ (A \ bigV G m).card
  c2 : ∀ J, MaxIndep G J → (J \ bigV G m).card = (A \ bigV G m).card →
    ∑ v ∈ J \ bigV G m, degIn G (bigV G m) v ≤ ∑ v ∈ A \ bigV G m, degIn G (bigV G m) v
  adm : Adm G m A R
  max : ∀ R', Adm G m A R' → R'.card ≤ R.card

theorem MinFail.exists_choice (hG : MinFail G m) : ∃ A R, Choice G m A R := by
  classical
  obtain ⟨A₀, hA₀⟩ := exists_maxIndep G
  obtain ⟨A₁, h1, h1max⟩ := (univ.filter fun J => MaxIndep G J).exists_max_image
    (fun J => (J \ bigV G m).card) ⟨A₀, mem_filter.mpr ⟨mem_univ _, hA₀⟩⟩
  obtain ⟨A, h2, h2max⟩ := (univ.filter fun J => MaxIndep G J ∧
      (J \ bigV G m).card = (A₁ \ bigV G m).card).exists_max_image
    (fun J => ∑ v ∈ J \ bigV G m, degIn G (bigV G m) v)
    ⟨A₁, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h1).2, rfl⟩⟩
  obtain ⟨hA, hAc⟩ := (mem_filter.mp h2).2
  obtain ⟨R, h3, h3max⟩ := (univ.filter fun R => Adm G m A R).exists_max_image card
    ⟨∅, mem_filter.mpr ⟨mem_univ _, by simp [Adm]⟩⟩
  refine ⟨A, R, hG, hA, ?_, ?_, (mem_filter.mp h3).2, ?_⟩
  · intro J hJ
    rw [hAc]
    exact h1max J (mem_filter.mpr ⟨mem_univ _, hJ⟩)
  · intro J hJ hc
    exact h2max J (mem_filter.mpr ⟨mem_univ _, hJ, hc.trans hAc⟩)
  · intro R' hR'
    exact h3max R' (mem_filter.mpr ⟨mem_univ _, hR'⟩)

omit [DecidableEq V] in
theorem degIn_add_one_le {J : Finset V} {v w : V} (h : G.Adj v w) (hw : w ∉ J) :
    degIn G J v + 1 ≤ G.degree v := by
  classical
  have hsub : insert w (anchors G J v) ⊆ anchors G univ v := by
    intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · exact mem_anchors.mpr ⟨mem_univ _, h⟩
    · exact mem_anchors.mpr ⟨mem_univ _, (mem_anchors.mp hu).2⟩
  have h1 := card_le_card hsub
  rw [card_insert_of_notMem (fun t => hw (mem_anchors.mp t).1)] at h1
  have h2 : (anchors G univ v).card = G.degree v := degIn_univ v
  unfold degIn
  omega

omit [Fintype V] [DecidableEq V] in
/-- Double counting the edges between two sets. -/
theorem sum_degIn_comm (S T : Finset V) :
    ∑ u ∈ S, degIn G T u = ∑ w ∈ T, degIn G S w := by
  unfold degIn anchors
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => sum_congr rfl fun u _ => ?_
  simp only [G.adj_comm]

/-- The private set `P_u` of §4: `u`, and the outside vertices whose only neighbour in `A'` is
`u`; vertices of the cliques of `R` are excluded. -/
def priv (G : SimpleGraph V) [DecidableRel G.Adj] (A' : Finset V) (R : Finset (Finset V)) (u : V) :
    Finset V :=
  univ.filter fun w => w ∉ cup R ∧ (w = u ∨ (w ∉ A' ∧ anchors G A' w = {u}))

namespace Choice

variable {A : Finset V} {R : Finset (Finset V)} (hC : Choice G m A R)
include hC

theorem cup_subset : cup R ⊆ bigV G m := by
  intro v hv
  obtain ⟨Z, hZ, hvZ⟩ := mem_cup.mp hv
  exact mem_bigV.mpr ⟨Z, hC.adm.1 Z hZ, hvZ⟩

theorem card_split : (A \ cup R).card + R.card = A.card := by
  have h1 : (A ∩ cup R).card = R.card := by
    have heq : A ∩ cup R = R.biUnion fun Z => Z ∩ A := by
      ext v
      simp only [mem_inter, mem_biUnion]
      constructor
      · rintro ⟨h, Z, hZ, hv⟩; exact ⟨Z, hZ, hv, h⟩
      · rintro ⟨Z, hZ, hv, h⟩; exact ⟨h, Z, hZ, hv⟩
    rw [heq, card_biUnion (fun Z hZ Z' hZ' hne =>
      (hC.hG.big_disjoint (hC.adm.1 Z hZ) (hC.adm.1 Z' hZ') hne).mono inter_subset_left
        inter_subset_left)]
    rw [sum_congr rfl (g := fun _ => 1), sum_const, smul_eq_mul, mul_one]
    intro Z hZ
    obtain ⟨u, hu, huA⟩ := hC.adm.2.1 Z hZ
    refine card_eq_one.mpr ⟨u, ?_⟩
    ext v
    rw [mem_inter, mem_singleton]
    constructor
    · rintro ⟨hv, hvA⟩
      by_contra hne
      exact hC.hA.indep v hvA u huA ((hC.adm.1 Z hZ).clique v hv u hu hne)
    · rintro rfl; exact ⟨hu, huA⟩
  have := card_inter_add_card_sdiff A (cup R)
  omega

/-- A big clique outside `R` is disjoint from the cliques of `R`. -/
theorem disjoint_of_big {Z : Finset V} (hZ : Big G m Z) {v : V} (hv : v ∈ Z) (hvR : v ∉ cup R) :
    Disjoint (cup R) Z := by
  rw [Finset.disjoint_left]
  intro x hx hxZ
  obtain ⟨Z', hZ', hxZ'⟩ := mem_cup.mp hx
  by_cases h : Z' = Z
  · subst h; exact hvR (mem_cup.mpr ⟨Z', hZ', hv⟩)
  · exact Finset.disjoint_left.mp (hC.hG.big_disjoint (hC.adm.1 Z' hZ') hZ h) hxZ' hxZ

/-- A vertex in a big clique outside `R` has at most three neighbours in the cliques of `R`. -/
theorem e_le_of_big {v : V} (hvR : v ∉ cup R) (hv : v ∈ bigV G m) : degIn G (cup R) v ≤ 3 := by
  obtain ⟨Z, hZ, hvZ⟩ := mem_bigV.mp hv
  have hd := hC.disjoint_of_big hZ hvZ hvR
  have h1 : degIn G (cup R) v ≤ (G.neighborFinset v \ Z).card := by
    refine card_le_card ?_
    intro x hx
    obtain ⟨h1, h2⟩ := mem_anchors.mp hx
    exact mem_sdiff.mpr ⟨(G.mem_neighborFinset v x).mpr h2, Finset.disjoint_left.mp hd h1⟩
  have h2 := hC.hG.out_le hZ hvZ
  have := hZ.large
  have := hC.hG.hm
  omega

omit [Fintype V] hC in
theorem _root_.BK9.disjoint_sdiff_cup (A : Finset V) (R : Finset (Finset V)) :
    Disjoint (A \ cup R) (cup R) := sdiff_disjoint

theorem sdiff_big_subset : A \ bigV G m ⊆ A \ cup R :=
  sdiff_subset_sdiff Subset.rfl hC.cup_subset

omit [Fintype V] hC in
theorem mono_deg {S : Finset (Finset V)} (hS : S ⊆ R) (x : V) :
    degIn G (cup S) x ≤ degIn G (cup R) x := degIn_mono (cup_mono hS) x

theorem maxIndep_of_card {J : Finset V} (hJ : Indep G J) (hc : J.card = A.card) : MaxIndep G J :=
  ⟨hJ, fun K hK => hc ▸ hC.hA.maximum K hK⟩

/-- **Lemma 6.** `A' = A \ ∪R` dominates the rest of the graph outside the cliques of `R`. -/
theorem dominates {v : V} (hvR : v ∉ cup R) (hvA : v ∉ A) : 1 ≤ degIn G (A \ cup R) v := by
  by_contra hlt
  have hno : ∀ u ∈ A \ cup R, ¬ G.Adj v u := fun u hu h => hlt (degIn_pos_iff.mpr ⟨u, hu, h⟩)
  have hvA' : v ∉ A \ cup R := fun h => hvA (mem_sdiff.mp h).1
  have hind : Indep G (A \ cup R ∪ {v}) := by
    rw [union_comm, ← insert_eq]
    exact (hC.hA.indep.mono sdiff_subset).insert_of hno
  have hsplit := hC.card_split
  have hdeg := hC.hG.deg v
  rcases hC.hG.extension hC.adm.1 hC.adm.2.2 Subset.rfl Subset.rfl (disjoint_sdiff_cup A R)
    (disjoint_singleton_left.mpr hvR) (by simp) (disjoint_singleton_right.mpr hvA') hind with
    ⟨J, hJ, hc, -, -⟩ | ⟨S, hS, -, hsum⟩
  · have := hC.hA.maximum J hJ
    rw [card_singleton] at hc
    omega
  · rw [sum_singleton] at hsum
    obtain ⟨hm8, h9⟩ := hC.hG.one_vertex (fun Z hZ => hC.adm.1 Z (hS hZ))
      (fun h => hvR (cup_mono hS h)) hsum
    have h9R := h9.trans (mono_deg (G := G) hS v)
    have hvB : v ∉ bigV G m := by
      intro h
      have := hC.e_le_of_big hvR h
      omega
    obtain ⟨w, hwR, hvw⟩ := degIn_pos_iff.mp (show 0 < degIn G (cup R) v by omega)
    obtain ⟨Z₀, hZ₀, hwZ₀⟩ := mem_cup.mp hwR
    have hRpos : 0 < R.card := card_pos.mpr ⟨Z₀, hZ₀⟩
    rcases hC.hG.extension hC.adm.1 hC.adm.2.2 (erase_subset Z₀ R) Subset.rfl
      (disjoint_sdiff_cup A R) (disjoint_singleton_left.mpr hvR) (by simp)
      (disjoint_singleton_right.mpr hvA') hind with ⟨J, hJ, hc, hJ1, -⟩ | ⟨S', hS', -, hsum'⟩
    · rw [card_singleton, card_erase_of_mem hZ₀] at hc
      have hmax := hC.c1 J (hC.maxIndep_of_card hJ (by omega))
      have hsub : insert v (A \ bigV G m) ⊆ J \ bigV G m := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_sdiff.mpr ⟨hJ1 (mem_union_right _ (mem_singleton_self _)), hvB⟩
        · exact mem_sdiff.mpr ⟨hJ1 (mem_union_left _ (hC.sdiff_big_subset hx)),
            (mem_sdiff.mp hx).2⟩
      have h1 := card_le_card hsub
      rw [card_insert_of_notMem (fun h => hvA (mem_sdiff.mp h).1)] at h1
      omega
    · rw [sum_singleton] at hsum'
      have hS'R := hS'.trans (erase_subset Z₀ R)
      obtain ⟨-, h9'⟩ := hC.hG.one_vertex (fun Z hZ => hC.adm.1 Z (hS'R hZ))
        (fun h => hvR (cup_mono hS'R h)) hsum'
      have hw' : w ∉ cup S' := by
        intro h
        obtain ⟨Z, hZ, hwZ⟩ := mem_cup.mp h
        obtain ⟨hne, hZR⟩ := mem_erase.mp (hS' hZ)
        exact Finset.disjoint_left.mp
          (hC.hG.big_disjoint (hC.adm.1 Z hZR) (hC.adm.1 Z₀ hZ₀) hne) hwZ hwZ₀
      have := degIn_add_one_le hvw hw'
      omega

/-! ### Private sets -/

omit hC in
theorem _root_.BK9.mem_priv {A' : Finset V} {u w : V} :
    w ∈ priv G A' R u ↔ w ∉ cup R ∧ (w = u ∨ (w ∉ A' ∧ anchors G A' w = {u})) := by
  simp [priv]

omit hC in
theorem _root_.BK9.priv_adj {A' : Finset V} {u w : V} (hw : w ∈ priv G A' R u) (hne : w ≠ u) :
    G.Adj w u ∧ w ∉ A' := by
  rcases (mem_priv.mp hw).2 with h | ⟨h1, h2⟩
  · exact absurd h hne
  · exact ⟨(mem_anchors.mp (by rw [h2]; exact mem_singleton_self u)).2, h1⟩

theorem priv_no_adj {u w : V} (hu : u ∈ A \ cup R) (hw : w ∈ priv G (A \ cup R) R u) :
    ∀ x ∈ (A \ cup R).erase u, ¬ G.Adj w x := by
  intro x hx hadj
  obtain ⟨hxu, hxA⟩ := mem_erase.mp hx
  rcases (mem_priv.mp hw).2 with rfl | ⟨-, h2⟩
  · exact hC.hA.indep w (mem_sdiff.mp hu).1 x (mem_sdiff.mp hxA).1 hadj
  · have : x ∈ anchors G (A \ cup R) w := mem_anchors.mpr ⟨hxA, hadj⟩
    rw [h2, mem_singleton] at this
    exact hxu this

omit hC in
theorem _root_.BK9.priv_notMem_erase {A' : Finset V} {u w : V} (hw : w ∈ priv G A' R u) :
    w ∉ A'.erase u := by
  intro h
  obtain ⟨h1, h2⟩ := mem_erase.mp h
  exact (priv_adj hw h1).2 h2

omit hC in
/-- Both members of a nonadjacent pair of `P_u` differ from `u`. -/
theorem _root_.BK9.priv_ne {A' : Finset V} {u x y : V} (hy : y ∈ priv G A' R u)
    (hxy : x ≠ y) (hadj : ¬ G.Adj x y) : x ≠ u := by
  rintro rfl
  exact hadj (priv_adj hy hxy.symm).1.symm

/-- **Lemma 7(a).** -/
theorem pair {u x y : V} (hu : u ∈ A \ cup R) (hx : x ∈ priv G (A \ cup R) R u)
    (hy : y ∈ priv G (A \ cup R) R u) (hxy : x ≠ y) (hadj : ¬ G.Adj x y) :
    ∃ S ⊆ R, 2 ≤ S.card ∧ (m - 7) * S.card + 6 + (S.filter fun Z => Z.card = m).card ≤
      degIn G (cup S) x + degIn G (cup S) y := by
  have hxR := (mem_priv.mp hx).1
  have hyR := (mem_priv.mp hy).1
  have hdis : Disjoint ((A \ cup R).erase u) {x, y} := by
    rw [Finset.disjoint_right]
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact priv_notMem_erase hx
    · rw [mem_singleton.mp ht]; exact priv_notMem_erase hy
  have hind : Indep G ((A \ cup R).erase u ∪ {x, y}) := by
    have heq : (A \ cup R).erase u ∪ {x, y} = insert x (insert y ((A \ cup R).erase u)) := by
      ext t; simp only [mem_union, mem_insert, mem_singleton]; tauto
    rw [heq]
    refine ((hC.hA.indep.mono ((erase_subset _ _).trans sdiff_subset)).insert_of
      (hC.priv_no_adj hu hy)).insert_of ?_
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact hadj
    · exact hC.priv_no_adj hu hx t ht
  rcases hC.hG.extension hC.adm.1 hC.adm.2.2 Subset.rfl (erase_subset u _)
    ((disjoint_sdiff_cup A R).mono_left (erase_subset _ _))
    (by
      rw [Finset.disjoint_left]
      intro t ht
      rcases mem_insert.mp ht with rfl | ht
      · exact hxR
      · rw [mem_singleton.mp ht]; exact hyR) card_le_two hdis hind with
    ⟨J, hJ, hc, -, -⟩ | ⟨S, hS, h2, hsum⟩
  · exfalso
    have h1 := hC.hA.maximum J hJ
    rw [card_pair hxy, card_erase_of_mem hu] at hc
    have h2 := hC.card_split
    have h3 := card_pos.mpr ⟨u, hu⟩
    omega
  · rw [sum_pair hxy] at hsum
    exact ⟨S, hS, h2, hsum⟩

/-- **Lemma 7(b).** -/
theorem priv_small {u z : V} (hu : u ∈ A \ cup R) (hz : z ∈ priv G (A \ cup R) R u) (hzu : z ≠ u)
    (hzB : z ∉ bigV G m) :
    u ∉ bigV G m ∧ degIn G (bigV G m) z ≤ degIn G (bigV G m) u := by
  have hzR := (mem_priv.mp hz).1
  have huR := (mem_sdiff.mp hu).2
  have hzA : z ∉ A := fun h => (priv_adj hz hzu).2 (mem_sdiff.mpr ⟨h, hzR⟩)
  have hind : Indep G ((A \ cup R).erase u ∪ {z}) := by
    rw [union_comm, ← insert_eq]
    exact (hC.hA.indep.mono ((erase_subset _ _).trans sdiff_subset)).insert_of
      (hC.priv_no_adj hu hz)
  rcases hC.hG.extension hC.adm.1 hC.adm.2.2 Subset.rfl (erase_subset u _)
    ((disjoint_sdiff_cup A R).mono_left (erase_subset _ _)) (disjoint_singleton_left.mpr hzR)
    (by simp) (disjoint_singleton_right.mpr (priv_notMem_erase hz)) hind with
    ⟨J, hJ, hc, hJ1, hJ2⟩ | ⟨S, hS, -, hsum⟩
  · rw [card_singleton, card_erase_of_mem hu] at hc
    have h2 := hC.card_split
    have h3 := card_pos.mpr ⟨u, hu⟩
    have hJmax := hC.maxIndep_of_card hJ (by omega)
    -- the part of `J` outside big cliques
    have heq : J \ bigV G m = insert z ((A \ bigV G m).erase u) := by
      ext t
      simp only [mem_sdiff, mem_insert, mem_erase]
      constructor
      · rintro ⟨htJ, htB⟩
        rcases mem_union.mp (hJ2 htJ) with h | h
        · rcases mem_union.mp h with h | h
          · obtain ⟨h4, h5⟩ := mem_erase.mp h
            exact Or.inr ⟨h4, (mem_sdiff.mp h5).1, htB⟩
          · exact Or.inl (mem_singleton.mp h)
        · exact absurd (hC.cup_subset h) htB
      · rintro (rfl | ⟨h4, h5, h6⟩)
        · exact ⟨hJ1 (mem_union_right _ (mem_singleton_self _)), hzB⟩
        · exact ⟨hJ1 (mem_union_left _ (mem_erase.mpr
            ⟨h4, mem_sdiff.mpr ⟨h5, fun h => h6 (hC.cup_subset h)⟩⟩)), h6⟩
    have hzn : z ∉ (A \ bigV G m).erase u := fun h =>
      hzA (mem_sdiff.mp (mem_of_mem_erase h)).1
    have huB : u ∉ bigV G m := by
      intro huB
      have h4 := hC.c1 J hJmax
      rw [heq, card_insert_of_notMem hzn,
        erase_eq_of_notMem (fun h => (mem_sdiff.mp h).2 huB)] at h4
      omega
    refine ⟨huB, ?_⟩
    have huAB : u ∈ A \ bigV G m := mem_sdiff.mpr ⟨(mem_sdiff.mp hu).1, huB⟩
    have h4 := hC.c2 J hJmax (by
      rw [heq, card_insert_of_notMem hzn, card_erase_of_mem huAB]
      have := card_pos.mpr ⟨u, huAB⟩
      omega)
    rw [heq, sum_insert hzn, ← add_sum_erase _ _ huAB] at h4
    omega
  · exfalso
    rw [sum_singleton] at hsum
    obtain ⟨hm8, h9⟩ := hC.hG.one_vertex (fun Z hZ => hC.adm.1 Z (hS hZ))
      (fun h => hzR (cup_mono hS h)) hsum
    have h1 := degIn_add_one_le (priv_adj hz hzu).1 (fun h => huR (cup_mono hS h))
    have := hC.hG.deg z
    omega

/-- **Lemma 7(c).** If `P_u` is a clique, it has at most `m - 2` vertices. -/
theorem priv_clique {u : V} (hu : u ∈ A \ cup R)
    (hcl : ∀ a ∈ priv G (A \ cup R) R u, ∀ b ∈ priv G (A \ cup R) R u, a ≠ b → G.Adj a b) :
    (priv G (A \ cup R) R u).card < m - 1 := by
  by_contra hlt
  obtain ⟨Z, hZ, hPZ⟩ := exists_big (m := m) hcl (not_lt.mp hlt)
  obtain ⟨huA, huR⟩ := mem_sdiff.mp hu
  have huZ : u ∈ Z := hPZ (mem_priv.mpr ⟨huR, Or.inl rfl⟩)
  have hZR : Z ∉ R := fun h => huR (mem_cup.mpr ⟨Z, h, huZ⟩)
  have hsub : A \ cup (insert Z R) ⊆ (A \ cup R).erase u := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hx
    refine mem_erase.mpr ⟨?_, mem_sdiff.mpr ⟨h1, fun h => h2 (cup_mono (subset_insert _ _) h)⟩⟩
    rintro rfl
    exact h2 (mem_cup.mpr ⟨Z, mem_insert_self _ _, huZ⟩)
  have hadm : Adm G m A (insert Z R) := by
    refine ⟨?_, ?_, ?_⟩
    · intro Z' hZ'
      rcases mem_insert.mp hZ' with rfl | h
      · exact hZ
      · exact hC.adm.1 Z' h
    · intro Z' hZ'
      rcases mem_insert.mp hZ' with rfl | h
      · exact ⟨u, huZ, huA⟩
      · exact hC.adm.2.1 Z' h
    · intro Z' hZ'
      rcases mem_insert.mp hZ' with rfl | h
      · refine (not_lt.mp hlt).trans (card_le_card ?_)
        intro w hw
        exact mem_filter.mpr ⟨hPZ hw, fun x hx => hC.priv_no_adj hu hw x (hsub hx)⟩
      · refine (hC.adm.2.2 Z' h).trans (card_le_card ?_)
        intro w hw
        obtain ⟨h1, h2⟩ := mem_filter.mp hw
        exact mem_filter.mpr ⟨h1, fun x hx => h2 x (mem_of_mem_erase (hsub hx))⟩
  have := hC.max _ hadm
  rw [card_insert_of_notMem hZR] at this
  omega

/-- **Lemma 8.** A private set with at least `m - 1` vertices forces `m = 8`, has exactly seven
vertices and sends at least 18 edges to the `(m-1)`-cliques of `R`. -/
theorem exceptional {u : V} (hu : u ∈ A \ cup R)
    (hp : m - 1 ≤ (priv G (A \ cup R) R u).card) :
    m = 8 ∧ (priv G (A \ cup R) R u).card = 7 ∧
      18 ≤ ∑ w ∈ priv G (A \ cup R) R u, degIn G (cup (R.filter fun Z => Z.card = m - 1)) w := by
  have hm := hC.hG.hm
  have huR := (mem_sdiff.mp hu).2
  set P := priv G (A \ cup R) R u with hPdef
  have hPR : ∀ w ∈ P, w ∉ cup R := fun w hw => (mem_priv.mp hw).1
  -- a nonadjacent pair, one member of which has many neighbours in the cliques of `R`
  have hbig : ∃ x ∈ P, x ≠ u ∧ m ≤ degIn G (cup R) x + 4 := by
    have hncl : ¬ ∀ a ∈ P, ∀ b ∈ P, a ≠ b → G.Adj a b := fun h => by
      have : P.card < m - 1 := hC.priv_clique hu h
      omega
    push Not at hncl
    obtain ⟨x, hx, y, hy, hxy, hadj⟩ := hncl
    obtain ⟨S, hS, hs2, hsum⟩ := hC.pair hu hx hy hxy hadj
    have h1 := mono_deg (G := G) hS x
    have h2 := mono_deg (G := G) hS y
    have h3 := Nat.mul_le_mul_left (m - 7) hs2
    have hxu := priv_ne hy hxy hadj
    have hyu := priv_ne hx hxy.symm (fun h => hadj h.symm)
    by_cases h : m ≤ degIn G (cup R) x + 4
    · exact ⟨x, hx, hxu, h⟩
    · exact ⟨y, hy, hyu, by omega⟩
  obtain ⟨x, hx, hxu, hx4⟩ := hbig
  have hxB : x ∉ (bigV G m) := fun h => by
    have := hC.e_le_of_big (hPR x hx) h
    omega
  obtain ⟨huB, hqx⟩ := hC.priv_small hu hx hxu hxB
  have hRB : ∀ z, degIn G (cup R) z ≤ degIn G (bigV G m) z := fun z => degIn_mono hC.cup_subset z
  have hqu : m ≤ degIn G (bigV G m) u + 4 := by have := hRB x; omega
  -- `W = P ∩ (bigV G m)`
  set W := P ∩ (bigV G m) with hWdef
  have hWcard : degIn G (bigV G m) u + P.card ≤ W.card + m + 2 := by
    have h1 : (P.erase u ∪ anchors G (bigV G m) u).card ≤ m + 1 := by
      refine (card_le_card (t := anchors G univ u) ?_).trans
        ((degIn_univ (G := G) u).le.trans (hC.hG.deg u))
      intro t ht
      rcases mem_union.mp ht with h | h
      · obtain ⟨h1, h2⟩ := mem_erase.mp h
        exact mem_anchors.mpr ⟨mem_univ _, (priv_adj h2 h1).1.symm⟩
      · exact mem_anchors.mpr ⟨mem_univ _, (mem_anchors.mp h).2⟩
    have h2 : (P.erase u ∩ anchors G (bigV G m) u).card ≤ W.card := by
      refine card_le_card ?_
      intro t ht
      obtain ⟨h1, h2⟩ := mem_inter.mp ht
      exact mem_inter.mpr ⟨mem_of_mem_erase h1, (mem_anchors.mp h2).1⟩
    have h3 := card_union_add_card_inter (P.erase u) (anchors G (bigV G m) u)
    have huP : u ∈ P := mem_priv.mpr ⟨huR, Or.inl rfl⟩
    rw [card_erase_of_mem huP] at h3
    have h4 := card_pos.mpr ⟨u, huP⟩
    have h5 : (anchors G (bigV G m) u).card = degIn G (bigV G m) u := rfl
    omega
  -- facts about one `w ∈ W`
  have hwfacts : ∀ w ∈ W, ∃ Z, Big G m Z ∧ w ∈ Z ∧ u ∉ Z ∧ (P ∩ Z).card ≤ 3 ∧
      degIn G (P \ insert u Z) w + degIn G (cup R) w ≤ 2 := by
    intro w hw
    obtain ⟨hwP, hwB⟩ := mem_inter.mp hw
    obtain ⟨Z, hZ, hwZ⟩ := mem_bigV.mp hwB
    have huZ : u ∉ Z := fun h => huB (mem_bigV.mpr ⟨Z, hZ, h⟩)
    have hwu : w ≠ u := fun h => huZ (h ▸ hwZ)
    have hdis := hC.disjoint_of_big hZ hwZ (hPR w hwP)
    refine ⟨Z, hZ, hwZ, huZ, ?_, ?_⟩
    · refine (card_le_card ?_).trans (hC.hG.degIn_big_le hZ huZ)
      intro t ht
      obtain ⟨h1, h2⟩ := mem_inter.mp ht
      exact mem_anchors.mpr ⟨h2, (priv_adj h1 (fun h => huZ (h ▸ h2))).1.symm⟩
    · have hd : Disjoint (P \ insert u Z) (cup R) := by
        rw [Finset.disjoint_left]
        exact fun t ht => hPR t (mem_sdiff.mp ht).1
      rw [← degIn_union hd]
      have hsub : insert u (anchors G (P \ insert u Z ∪ cup R) w) ⊆ G.neighborFinset w \ Z := by
        intro t ht
        rcases mem_insert.mp ht with rfl | ht
        · exact mem_sdiff.mpr ⟨(G.mem_neighborFinset w t).mpr (priv_adj hwP hwu).1, huZ⟩
        · obtain ⟨h1, h2⟩ := mem_anchors.mp ht
          refine mem_sdiff.mpr ⟨(G.mem_neighborFinset w t).mpr h2, ?_⟩
          rcases mem_union.mp h1 with h | h
          · exact fun h3 => (mem_sdiff.mp h).2 (mem_insert_of_mem h3)
          · exact Finset.disjoint_left.mp hdis h
      have h1 := card_le_card hsub
      rw [card_insert_of_notMem (by
        intro h
        rcases mem_union.mp (mem_anchors.mp h).1 with h | h
        · exact (mem_sdiff.mp h).2 (mem_insert_self _ _)
        · exact huR h)] at h1
      have h2 := hC.hG.out_le hZ hwZ
      have h3 := hZ.large
      have h4 : (anchors G (P \ insert u Z ∪ cup R) w).card =
        degIn G (P \ insert u Z ∪ cup R) w := rfl
      omega
  -- nonadjacent pairs `z`, `w`
  have hpair : ∀ w ∈ W, degIn G (cup R) w ≤ 2 → ∀ z ∈ P, z ≠ w → ¬ G.Adj z w →
      m = 8 ∧ ∃ S ⊆ R, 2 ≤ S.card ∧
        S.card + 6 + (S.filter fun Z => Z.card = m).card ≤
          degIn G (cup S) z + degIn G (cup S) w ∧
        degIn G (cup S) z ≤ 3 * S.card ∧ degIn G (cup S) w ≤ degIn G (cup R) w ∧
        degIn G (cup S) z ≤ 8 ∧ degIn G (cup S) z ≤ degIn G (bigV G m) u := by
    intro w hw hw2 z hz hzw hadj
    obtain ⟨hwP, hwB⟩ := mem_inter.mp hw
    obtain ⟨S, hS, hs2, hsum⟩ := hC.pair hu hz hwP hzw hadj
    have h1 := hC.hG.degIn_cup_le (fun Z hZ => hC.adm.1 Z (hS hZ))
      (fun h => hPR z hz (cup_mono hS h))
    have h2 := mono_deg (G := G) hS w
    have hzu := priv_ne hwP hzw hadj
    have h3 := degIn_add_one_le (priv_adj hz hzu).1 (fun h => huR (cup_mono hS h))
    have h4 := hC.hG.deg z
    have hm8 : m = 8 := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 8 := ⟨m - 8, by omega⟩
      rw [show k + 8 - 7 = k + 1 by omega] at hsum
      rcases k with _ | _ | k
      · rfl
      · omega
      · have : 3 * S.card ≤ (k + 1 + 1 + 1) * S.card := Nat.mul_le_mul_right _ (by omega)
        omega
    have hsum' : S.card + 6 + (S.filter fun Z => Z.card = m).card ≤
        degIn G (cup S) z + degIn G (cup S) w := by
      have : (m - 7) * S.card = S.card := by rw [hm8]; omega
      omega
    have h5 := mono_deg (G := G) hS z
    have hzB : z ∉ (bigV G m) := fun h => by
      have := hC.e_le_of_big (hPR z hz) h
      omega
    have h6 := (hC.priv_small hu hz hzu hzB).2
    have h7 := hRB z
    exact ⟨hm8, S, hS, hs2, hsum', h1, h2, by omega, by omega⟩
  -- `W` is a clique
  have hWcl : ∀ a ∈ W, ∀ b ∈ W, a ≠ b → G.Adj a b := by
    intro a ha b hb hab
    by_contra hadj
    obtain ⟨_, -, -, -, -, ha2⟩ := hwfacts a ha
    obtain ⟨_, -, -, -, -, hb2⟩ := hwfacts b hb
    obtain ⟨-, S, hS, hs2, hsum, -, -, -, -⟩ :=
      hpair b hb (by omega) a (mem_inter.mp ha).1 hab hadj
    have h1 := mono_deg (G := G) hS a
    have h2 := mono_deg (G := G) hS b
    omega
  obtain ⟨w, hw⟩ : W.Nonempty := card_pos.mp (by omega)
  obtain ⟨Z, hZ, hwZ, huZ, hPZ, hout⟩ := hwfacts w hw
  set Q := P \ insert u Z with hQdef
  have hQP : ∀ z ∈ Q, z ∈ P ∧ z ≠ w := by
    intro z hz
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hz
    exact ⟨h1, fun h => h2 (mem_insert_of_mem (h ▸ hwZ))⟩
  have hQcard : P.card ≤ Q.card + 4 := by
    have hsub : P ⊆ insert u (P ∩ Z) ∪ Q := by
      intro t ht
      by_cases h1 : t = u
      · exact mem_union_left _ (h1 ▸ mem_insert_self _ _)
      · by_cases h2 : t ∈ Z
        · exact mem_union_left _ (mem_insert_of_mem (mem_inter.mpr ⟨ht, h2⟩))
        · exact mem_union_right _ (mem_sdiff.mpr ⟨ht, fun h => (mem_insert.mp h).elim h1 h2⟩)
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 := card_insert_le u (P ∩ Z)
    omega
  obtain ⟨z, hzQ, hzw⟩ : ∃ z ∈ Q, ¬ G.Adj z w := by
    by_contra hno
    push Not at hno
    have : Q.card ≤ degIn G Q w :=
      card_le_card fun t ht => mem_anchors.mpr ⟨ht, (hno t ht).symm⟩
    omega
  have hWsub : W ⊆ (P ∩ Z) ∪ anchors G Q w := by
    intro t ht
    by_cases h : t ∈ Z
    · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, h⟩)
    · refine mem_union_right _ (mem_anchors.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp ht).1, ?_⟩, ?_⟩)
      · intro h'
        rcases mem_insert.mp h' with rfl | h'
        · exact huB (mem_inter.mp ht).2
        · exact h h'
      · exact hWcl w hw t ht (fun e => h (e ▸ hwZ))
  have hW3 : W.card ≤ 3 + degIn G Q w := by
    have h1 := (card_le_card hWsub).trans (card_union_le _ _)
    have h2 : (anchors G Q w).card = degIn G Q w := rfl
    omega
  obtain ⟨hm8, S, hS, hs2, hsum, h3s, hwR, h8, hqz⟩ :=
    hpair w hw (by omega) z (hQP z hzQ).1 (hQP z hzQ).2 hzw
  have hw2 : degIn G (cup R) w = 2 := by omega
  have hQw : degIn G Q w = 0 := by omega
  have hp7 : P.card = 7 := by omega
  have hqu6 : degIn G (bigV G m) u ≤ 6 := by omega
  refine ⟨hm8, hp7, ?_⟩
  -- every `z ∈ Q` has six neighbours in the `(m-1)`-cliques
  have hsix : ∀ t ∈ Q, 6 ≤ degIn G (cup (R.filter fun Z => Z.card = m - 1)) t := by
    intro t ht
    have hadj : ¬ G.Adj t w := fun h => by
      have := degIn_pos_iff.mpr ⟨t, ht, h.symm⟩
      omega
    obtain ⟨-, S', hS', hs2', hsum', -, hwR', -, hqt⟩ :=
      hpair w hw (by omega) t (hQP t ht).1 (hQP t ht).2 hadj
    have h0 : (S'.filter fun Z => Z.card = m).card = 0 := by omega
    have hsub : S' ⊆ R.filter fun Z => Z.card = m - 1 := by
      intro Y hY
      refine mem_filter.mpr ⟨hS' hY, ?_⟩
      have h1 := hC.hG.big_card_le (hC.adm.1 Y (hS' hY))
      have h2 := (hC.adm.1 Y (hS' hY)).large
      have h3 : Y.card ≠ m := fun h => by
        have : Y ∈ S'.filter fun Z => Z.card = m := mem_filter.mpr ⟨hY, h⟩
        rw [card_eq_zero.mp h0] at this
        exact notMem_empty _ this
      omega
    have := degIn_mono (G := G) (cup_mono hsub) t
    omega
  have h1 : Q.card * 6 ≤ ∑ t ∈ Q, degIn G (cup (R.filter fun Z => Z.card = m - 1)) t := by
    simpa using card_nsmul_le_sum Q _ 6 hsix
  have h2 := sum_le_sum_of_subset (f := fun w =>
    degIn G (cup (R.filter fun Z => Z.card = m - 1)) w) (show Q ⊆ P from sdiff_subset)
  omega

/-! ### The count -/

/-- **§5.** The extremal choice is contradictory. -/
theorem false : False := by
  have hm := hC.hG.hm
  set A' := A \ cup R with hA'
  set V' := univ \ cup R with hV'
  set P := priv G A' R with hP
  set Rm := R.filter fun Z => Z.card = m - 1 with hRm
  have hA'V' : A' ⊆ V' := sdiff_subset_sdiff (subset_univ _) Subset.rfl
  have hPV' : ∀ u, P u ⊆ V' := fun u w hw => mem_sdiff.mpr ⟨mem_univ _, (mem_priv.mp hw).1⟩
  have hindA : Indep G A' := hC.hA.indep.mono sdiff_subset
  -- sizes
  have hn := hC.hG.card_eq hC.hA
  have hsplit := hC.card_split
  have hV'card : V'.card + (cup R).card = Fintype.card V := by
    rw [hV', card_sdiff_add_card_eq_card (subset_univ _), card_univ]
  have hcup : (cup R).card + Rm.card = m * R.card := by
    rw [cup, card_biUnion (t := id) (fun Z hZ Z' hZ' hne =>
      hC.hG.big_disjoint (hC.adm.1 Z hZ) (hC.adm.1 Z' hZ') hne), hRm, card_filter,
      ← sum_add_distrib, sum_congr rfl (g := fun _ => m), sum_const, smul_eq_mul, mul_comm]
    intro Z hZ
    have h1 := hC.hG.big_card_le (hC.adm.1 Z hZ)
    have h2 := (hC.adm.1 Z hZ).large
    simp only [id]
    split_ifs <;> omega
  -- every vertex outside the cliques is counted at least twice
  have hpoint : ∀ w ∈ V', 2 ≤ degIn G A' w + (if w ∈ A' then 1 else 0) +
      (A'.filter fun u => w ∈ P u).card := by
    intro w hw
    have hwR := (mem_sdiff.mp hw).2
    by_cases hwA : w ∈ A'
    · have : 0 < (A'.filter fun u => w ∈ P u).card :=
        card_pos.mpr ⟨w, mem_filter.mpr ⟨hwA, mem_priv.mpr ⟨hwR, Or.inl rfl⟩⟩⟩
      simp only [hwA, ite_true]; omega
    · have h1 : 1 ≤ degIn G A' w :=
        hC.dominates hwR (fun h => hwA (mem_sdiff.mpr ⟨h, hwR⟩))
      by_cases h2 : degIn G A' w = 1
      · obtain ⟨u, hu⟩ := card_eq_one.mp h2
        have huA : u ∈ A' := (mem_anchors.mp (by rw [hu]; exact mem_singleton_self u)).1
        have : 0 < (A'.filter fun u => w ∈ P u).card :=
          card_pos.mpr ⟨u, mem_filter.mpr ⟨huA, mem_priv.mpr ⟨hwR, Or.inr ⟨hwA, hu⟩⟩⟩⟩
        omega
      · omega
  have hlower : 2 * V'.card ≤ ∑ u ∈ A', ((P u).card + degIn G V' u + 1) := by
    have h1 := card_nsmul_le_sum V' _ 2 hpoint
    rw [smul_eq_mul, sum_add_distrib, sum_add_distrib, sum_degIn_comm V' A'] at h1
    have h2 : ∑ w ∈ V', (if w ∈ A' then 1 else 0) = A'.card := by
      rw [← card_filter]
      congr 1
      ext w
      simp only [mem_filter, and_iff_right_iff_imp]
      exact fun h => hA'V' h
    have h3 : ∑ w ∈ V', (A'.filter fun u => w ∈ P u).card = ∑ u ∈ A', (P u).card := by
      simp only [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [← card_filter]
      congr 1
      ext w
      simp only [mem_filter, and_iff_right_iff_imp]
      exact fun h => hPV' u h
    rw [h2, h3] at h1
    rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
    omega
  -- the exceptional vertices
  set T := A'.filter fun u => m - 1 ≤ (P u).card with hT
  have hupper : ∑ u ∈ A', ((P u).card + degIn G V' u + 1) ≤ 2 * m * A'.card + T.card := by
    have h1 : ∀ u ∈ A', (P u).card + degIn G V' u + 1 ≤
        2 * m + (if m - 1 ≤ (P u).card then 1 else 0) := by
      intro u hu
      have h2 := (degIn_le_degree (G := G) V' u).trans (hC.hG.deg u)
      split_ifs with h
      · obtain ⟨h8, h7, -⟩ := hC.exceptional hu h
        have h7' : (P u).card = 7 := h7
        omega
      · omega
    refine (sum_le_sum h1).trans ?_
    rw [sum_add_distrib, sum_const, smul_eq_mul, ← card_filter, mul_comm]
  have hTbig : 2 + 2 * Rm.card ≤ T.card := by
    have e1 : m * A.card = m * A'.card + m * R.card := by rw [← hsplit]; ring
    have e2 : 2 * m * A'.card = 2 * (m * A'.card) := by ring
    omega
  obtain ⟨u₀, hu₀⟩ : T.Nonempty := card_pos.mp (by omega)
  have hm8 : m = 8 := (hC.exceptional (mem_filter.mp hu₀).1 (mem_filter.mp hu₀).2).1
  -- 18 edges per exceptional vertex, at most 21 per 7-clique
  have h18 : T.card * 18 ≤ ∑ w ∈ V', degIn G (cup Rm) w := by
    have h1 := card_nsmul_le_sum T (fun u => ∑ w ∈ P u, degIn G (cup Rm) w) 18
      (fun u hu => (hC.exceptional (mem_filter.mp hu).1 (mem_filter.mp hu).2).2.2)
    rw [smul_eq_mul] at h1
    refine h1.trans ?_
    rw [← sum_biUnion]
    · exact sum_le_sum_of_subset (biUnion_subset.mpr fun u _ => hPV' u)
    · intro u hu u' hu' hne
      rw [Function.onFun, Finset.disjoint_left]
      intro w hw hw'
      have huA := (mem_filter.mp hu).1
      have huA' := (mem_filter.mp hu').1
      rcases (mem_priv.mp hw).2 with rfl | ⟨h1, h2⟩
      · rcases (mem_priv.mp hw').2 with h3 | ⟨h3, -⟩
        · exact hne h3
        · exact h3 huA
      · rcases (mem_priv.mp hw').2 with rfl | ⟨-, h3⟩
        · exact h1 huA'
        · rw [h2] at h3; exact hne (singleton_injective h3)
  have h21 : ∑ w ∈ V', degIn G (cup Rm) w ≤ Rm.card * 21 := by
    rw [sum_degIn_comm]
    have h1 : ∀ z ∈ cup Rm, degIn G V' z ≤ 3 := by
      intro z hz
      obtain ⟨Z, hZ, hzZ⟩ := mem_cup.mp hz
      obtain ⟨hZR, hZc⟩ := mem_filter.mp hZ
      have h2 : degIn G V' z ≤ (G.neighborFinset z \ Z).card := by
        refine card_le_card ?_
        intro t ht
        obtain ⟨h3, h4⟩ := mem_anchors.mp ht
        exact mem_sdiff.mpr ⟨(G.mem_neighborFinset z t).mpr h4,
          fun h => (mem_sdiff.mp h3).2 (mem_cup.mpr ⟨Z, hZR, h⟩)⟩
      have h3 := hC.hG.out_le (hC.adm.1 Z hZR) hzZ
      omega
    have h2 : ∑ z ∈ cup Rm, degIn G V' z ≤ (cup Rm).card * 3 := by
      simpa using sum_le_card_nsmul (cup Rm) _ 3 h1
    have h3 : (cup Rm).card ≤ Rm.card * 7 :=
      card_biUnion_le_card_mul _ _ 7 (fun Z hZ => by
        have := (mem_filter.mp hZ).2
        simp only [id]; omega)
    omega
  omega

end Choice

/-- **Theorem A.** If `m ≥ 8`, `Δ(G) ≤ m + 1` and `G` has no `K_{m+1}`, then some independent set
`J` has `|V(G)| ≤ m |J|`.  With `m = D - 1` this is `α ≥ n / (D - 1)` for `D ≥ 9`. -/
theorem independence_bound (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (hm : 8 ≤ m)
    (hdeg : ∀ v, G.degree v ≤ m + 1) (hcf : G.CliqueFree (m + 1)) :
    ∃ J, Indep G J ∧ Fintype.card V ≤ m * J.card := by
  classical
  have key : ∀ R : Finset V, ∃ J ⊆ R, Indep G J ∧ R.card ≤ m * J.card := by
    intro R
    induction R using Finset.strongInduction with
    | H R ih =>
    by_contra hno
    push Not at hno
    let e : {x // x ∈ R} ↪ V := Function.Embedding.subtype _
    let G' : SimpleGraph {x // x ∈ R} := G.comap e
    have hind : ∀ J : Finset {x // x ∈ R}, Indep G' J → Indep G (J.map e) := by
      intro J hJ a ha b hb hab
      obtain ⟨a', ha', rfl⟩ := mem_map.mp ha
      obtain ⟨b', hb', rfl⟩ := mem_map.mp hb
      exact hJ a' ha' b' hb' hab
    have hmin : MinFail G' m := by
      refine ⟨hm, ?_, hcf.comap ⟨(SimpleGraph.Embedding.comap e G).toCopy⟩, ?_, ?_⟩
      · intro v
        refine le_trans ?_ (hdeg v.1)
        rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree,
          ← card_map e]
        refine card_le_card ?_
        intro u hu
        obtain ⟨u', hu', rfl⟩ := mem_map.mp hu
        exact (G.mem_neighborFinset v.1 u'.1).mpr ((G'.mem_neighborFinset v u').mp hu')
      · intro S hS
        have hlt : S.map e ⊂ R := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · intro x hx
            obtain ⟨x', -, rfl⟩ := mem_map.mp hx
            exact x'.2
          · intro heq
            apply hS
            ext x
            simp only [mem_univ, iff_true]
            have : e x ∈ S.map e := by rw [heq]; exact x.2
            exact (mem_map' e).mp this
        obtain ⟨J, hJS, hJ, hc⟩ := ih _ hlt
        refine ⟨J.subtype (· ∈ R), ?_, ?_, ?_⟩
        · intro x hx
          have := hJS (mem_subtype.mp hx)
          exact (mem_map' e).mp this
        · intro a ha b hb hab
          exact hJ a.1 (mem_subtype.mp ha) b.1 (mem_subtype.mp hb) hab
        · rw [card_map] at hc
          rw [card_subtype, filter_true_of_mem (fun x hx => hlt.1 (hJS hx))]
          exact hc
      · intro J hJ
        have h1 := hno (J.map e) (by
          intro x hx
          obtain ⟨x', -, rfl⟩ := mem_map.mp hx
          exact x'.2) (hind J hJ)
        rw [card_map] at h1
        simpa using h1
    obtain ⟨A, S, hC⟩ := hmin.exists_choice
    exact hC.false
  obtain ⟨J, -, hJ, hc⟩ := key univ
  exact ⟨J, hJ, by rwa [card_univ] at hc⟩

/-- **Corollary B.** A counterexample to BK at `Δ = 9` has at most `8 α` vertices. -/
theorem Counterexample.card_le {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : Counterexample G) {A : Finset V} (hA : MaxIndep G A) :
    Fintype.card V ≤ 8 * A.card := by
  classical
  obtain ⟨J, hJ, hc⟩ := independence_bound G (m := 8) le_rfl hG.degree_le hG.cliqueFree
  exact hc.trans (Nat.mul_le_mul_left 8 (hA.maximum J hJ))

end BK9
