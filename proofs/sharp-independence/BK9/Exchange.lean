import BK9.BigCliques

/-! # Choosing the independent set and exchanging private vertices

We first maximize the number of representatives outside big cliques, then
the sum of their degrees into big cliques. A missed pair with one endpoint
of low external degree extends with at most one omission, so these two
objectives also control exchanges with a pair.
-/

open Finset

namespace BK9

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m g : ℕ}

open Classical in
/-- The vertices lying in big cliques. -/
noncomputable def bigV (G : SimpleGraph V) (m g : ℕ) : Finset V :=
  univ.filter fun v => ∃ Z, Big G m g Z ∧ v ∈ Z

omit [DecidableRel G.Adj] in
theorem mem_bigV {v : V} : v ∈ bigV G m g ↔ ∃ Z, Big G m g Z ∧ v ∈ Z := by simp [bigV]

/-- The admissible families `𝓡` of §3, condition (*). -/
def Adm (G : SimpleGraph V) [DecidableRel G.Adj] (m g : ℕ) (A : Finset V) (R : Finset (Finset V)) :
    Prop :=
  (∀ Z ∈ R, Big G m g Z) ∧ (∀ Z ∈ R, ∃ u ∈ Z, u ∈ A) ∧
    ∀ Z ∈ R, m - g ≤ (Z.filter fun z => ∀ u ∈ A \ cup R, ¬ G.Adj z u).card

/-- The extremal choice of §3. -/
structure Choice (G : SimpleGraph V) [DecidableRel G.Adj] (m g : ℕ) (A : Finset V)
    (R : Finset (Finset V)) : Prop where
  hG : MinFail G m g
  hA : MaxIndep G A
  c1 : ∀ J, MaxIndep G J → (J \ bigV G m g).card ≤ (A \ bigV G m g).card
  c2 : ∀ J, MaxIndep G J → (J \ bigV G m g).card = (A \ bigV G m g).card →
    ∑ v ∈ J \ bigV G m g, degIn G (bigV G m g) v ≤ ∑ v ∈ A \ bigV G m g, degIn G (bigV G m g) v
  adm : Adm G m g A R
  max : ∀ R', Adm G m g A R' → R'.card ≤ R.card

theorem MinFail.exists_choice (hG : MinFail G m g) : ∃ A R, Choice G m g A R := by
  classical
  obtain ⟨A₀, hA₀⟩ := exists_maxIndep G
  obtain ⟨A₁, h1, h1max⟩ := (univ.filter fun J => MaxIndep G J).exists_max_image
    (fun J => (J \ bigV G m g).card) ⟨A₀, mem_filter.mpr ⟨mem_univ _, hA₀⟩⟩
  obtain ⟨A, h2, h2max⟩ := (univ.filter fun J => MaxIndep G J ∧
      (J \ bigV G m g).card = (A₁ \ bigV G m g).card).exists_max_image
    (fun J => ∑ v ∈ J \ bigV G m g, degIn G (bigV G m g) v)
    ⟨A₁, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h1).2, rfl⟩⟩
  obtain ⟨hA, hAc⟩ := (mem_filter.mp h2).2
  obtain ⟨R, h3, h3max⟩ := (univ.filter fun R => Adm G m g A R).exists_max_image card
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

variable {A : Finset V} {R : Finset (Finset V)} (hC : Choice G m g A R)
include hC

theorem cup_subset : cup R ⊆ bigV G m g := by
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
theorem disjoint_of_big {Z : Finset V} (hZ : Big G m g Z) {v : V} (hv : v ∈ Z) (hvR : v ∉ cup R) :
    Disjoint (cup R) Z := by
  rw [Finset.disjoint_left]
  intro x hx hxZ
  obtain ⟨Z', hZ', hxZ'⟩ := mem_cup.mp hx
  by_cases h : Z' = Z
  · subst h; exact hvR (mem_cup.mpr ⟨Z', hZ', hv⟩)
  · exact Finset.disjoint_left.mp (hC.hG.big_disjoint (hC.adm.1 Z' hZ') hZ h) hxZ' hxZ

/-- A vertex in a big clique outside `R` has at most `2g + 1` neighbours in the cliques of `R`. -/
theorem e_le_of_big {v : V} (hvR : v ∉ cup R) (hv : v ∈ bigV G m g) : degIn G (cup R) v ≤ 2 * g + 1 := by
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

theorem sdiff_big_subset : A \ bigV G m g ⊆ A \ cup R :=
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
  have hm := hC.hG.hm
  have hg := hC.hG.hg
  have hdeg := hC.hG.deg v
  have tryExt := hC.hG.extension hC.adm.1 hC.adm.2.2 Subset.rfl (disjoint_sdiff_cup A R)
    (disjoint_singleton_left.mpr hvR) (by simp) (disjoint_singleton_right.mpr hvA') hind
  have hvB : v ∉ bigV G m g := by
    intro hv
    rcases tryExt 0 (by decide) with ⟨J, hJ, hc, -⟩ | ⟨S, hS, _, hsum⟩
    · have := hC.hA.maximum J hJ
      rw [card_singleton] at hc
      omega
    · rw [sum_singleton] at hsum
      have := (mono_deg (G := G) hS v).trans (hC.e_le_of_big hvR hv)
      omega
  rcases tryExt 1 le_rfl with ⟨J,hJ,hc,hJ1⟩ | ⟨S,hS,hs2,hsum⟩
  · rw [card_singleton] at hc
    have := hC.hA.maximum J hJ
    have hmax := hC.c1 J (hC.maxIndep_of_card hJ (by omega))
    have hsub : insert v (A \ bigV G m g) ⊆ J \ bigV G m g := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_sdiff.mpr ⟨hJ1 (mem_union_right _ (mem_singleton_self _)), hvB⟩
      · exact mem_sdiff.mpr ⟨hJ1 (mem_union_left _ (hC.sdiff_big_subset hx)),
          (mem_sdiff.mp hx).2⟩
    have h1 := card_le_card hsub
    rw [card_insert_of_notMem (fun h => hvA (mem_sdiff.mp h).1)] at h1
    omega
  · rw [sum_singleton] at hsum
    have := Nat.mul_le_mul_left (m - 5*g - 2) hs2
    have := degIn_le_degree (G := G) (cup S) v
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

/-- Adding a new private vertex z outside big cliques cannot improve either
objective, even if another vertex is inserted at the same time. -/
theorem compare {u z : V} {J : Finset V} (hu : u ∈ A \ cup R)
    (hz : z ∈ priv G (A \ cup R) R u) (hzu : z ≠ u) (hzB : z ∉ bigV G m g)
    (hJ : Indep G J) (size : A.card ≤ J.card) (hzJ : z ∈ J) (sub : (A \ cup R).erase u ⊆ J) :
    u ∉ bigV G m g ∧ degIn G (bigV G m g) z ≤ degIn G (bigV G m g) u ∧
      ∀ y ∈ J, y ∉ A → y ≠ z → y ∈ bigV G m g := by
  have hzR := (mem_priv.mp hz).1
  have hzA : z ∉ A := fun h => (priv_adj hz hzu).2 (mem_sdiff.mpr ⟨h,hzR⟩)
  have hj := hC.maxIndep_of_card hJ (le_antisymm (hC.hA.maximum _ hJ) size)
  have inc : insert z ((A \ bigV G m g).erase u) ⊆ J \ bigV G m g := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_sdiff.mpr ⟨hzJ,hzB⟩
    obtain ⟨hne,ha⟩ := mem_erase.mp hx
    exact mem_sdiff.mpr ⟨sub (mem_erase.mpr ⟨hne,hC.sdiff_big_subset ha⟩),(mem_sdiff.mp ha).2⟩
  have hzn : z ∉ (A \ bigV G m g).erase u := fun h =>
    hzA (mem_sdiff.mp (mem_of_mem_erase h)).1
  have bound := hC.c1 J hj
  have low := card_le_card inc
  rw [card_insert_of_notMem hzn] at low
  have huB : u ∉ bigV G m g := by
    intro h
    rw [erase_eq_of_notMem (fun t => (mem_sdiff.mp t).2 h)] at low
    omega
  have ha : u ∈ A \ bigV G m g := mem_sdiff.mpr ⟨(mem_sdiff.mp hu).1,huB⟩
  have := card_pos.mpr ⟨u,ha⟩
  rw [card_erase_of_mem ha] at low
  have eq := eq_of_subset_of_card_le inc (by
    rw [card_insert_of_notMem hzn,card_erase_of_mem ha]; omega)
  have val := hC.c2 J hj (by omega)
  rw [← eq,sum_insert hzn,← add_sum_erase _ _ ha] at val
  refine ⟨huB,by omega,?_⟩
  intro y hy ny yz
  by_contra h
  have mem : y ∈ J \ bigV G m g := mem_sdiff.mpr ⟨hy,h⟩
  rw [← eq] at mem
  exact ny (mem_sdiff.mp (mem_of_mem_erase ((mem_insert.mp mem).resolve_left yz))).1

/-- A failed full extension with at most r contacts from the other endpoint. -/
def _root_.BK9.Block (G : SimpleGraph V) [DecidableRel G.Adj] (m g : ℕ)
    (A' : Finset V) (R : Finset (Finset V)) (x : V) (r : ℕ) : Prop :=
  ∃ S ⊆ R, 2 ≤ S.card ∧ (m - 5*g - 2) * S.card + (4*g+2) +
    (∑ Z ∈ S, surplus G m g A' Z) ≤ degIn G (cup S) x + r

theorem pair {u x y : V} (hu : u ∈ A \ cup R) (hx : x ∈ priv G (A \ cup R) R u)
    (hy : y ∈ priv G (A \ cup R) R u) (hxy : x ≠ y) (hadj : ¬ G.Adj x y) :
    Block G m g (A \ cup R) R x (degIn G (cup R) y) ∧
    (degIn G (cup R) y ≤ 2*g+1 →
      x ∉ bigV G m g ∧ y ∈ bigV G m g ∧ u ∉ bigV G m g ∧
        degIn G (bigV G m g) x ≤ degIn G (bigV G m g) u) := by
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
  have tryExt := hC.hG.extension hC.adm.1 hC.adm.2.2 (erase_subset u _)
    ((disjoint_sdiff_cup A R).mono_left (erase_subset _ _))
    (by
      rw [Finset.disjoint_left]
      intro t ht
      rcases mem_insert.mp ht with rfl | ht
      · exact hxR
      · rw [mem_singleton.mp ht]; exact hyR) card_le_two hdis hind
  have h2 := hC.card_split
  have h3 := card_pos.mpr ⟨u,hu⟩
  have hm := hC.hG.hm
  have block : Block G m g (A \ cup R) R x (degIn G (cup R) y) := by
    rcases tryExt 0 (by decide) with ⟨J,hJ,hc,-⟩ | ⟨S,hS,hs,hsum⟩
    · have := hC.hA.maximum J hJ
      rw [card_pair hxy,card_erase_of_mem hu] at hc
      omega
    · simp only [sum_pair hxy, ite_true, Nat.zero_add, Nat.mul_one] at hsum
      exact ⟨S,hS,hs,hsum.trans (Nat.add_le_add_left (mono_deg hS y) _)⟩
  refine ⟨block,fun small => ?_⟩
  have hxB : x ∉ bigV G m g := by
    intro h
    obtain ⟨S,hS,hs,hsum⟩ := block
    have := (mono_deg (G := G) hS x).trans (hC.e_le_of_big hxR h)
    have := Nat.mul_le_mul_left (m - 5*g - 2) hs
    omega
  have xu := priv_ne hy hxy hadj
  rcases tryExt 1 le_rfl with ⟨J,hJ,hc,sub⟩ | ⟨S,hS,hs,hsum⟩
  · rw [card_pair hxy,card_erase_of_mem hu] at hc
    obtain ⟨ub,q,big⟩ := hC.compare hu hx xu hxB hJ (by omega)
      (sub (mem_union_right _ (mem_insert_self _ _))) (subset_union_left.trans sub)
    have ny : y ∉ A := fun h => (priv_adj hy (priv_ne hx hxy.symm (fun e => hadj e.symm))).2
      (mem_sdiff.mpr ⟨h,hyR⟩)
    exact ⟨hxB,big y (sub (mem_union_right _ (by simp))) ny hxy.symm,ub,q⟩
  · rw [sum_pair hxy] at hsum
    have := Nat.mul_le_mul_left (m - 5*g - 2) hs
    have := mono_deg (G := G) hS y
    have := (degIn_le_degree (G := G) (cup S) x).trans (hC.hG.deg x)
    omega

theorem singleton_block {u z : V} (hu : u ∈ A \ cup R) (hz : z ∈ priv G (A \ cup R) R u)
    (hzu : z ≠ u) (hzB : z ∉ bigV G m g)
    (better : u ∉ bigV G m g → degIn G (bigV G m g) u < degIn G (bigV G m g) z) :
    Block G m g (A \ cup R) R z 0 := by
  have hzR := (mem_priv.mp hz).1
  have huR := (mem_sdiff.mp hu).2
  have hzA : z ∉ A := fun h => (priv_adj hz hzu).2 (mem_sdiff.mpr ⟨h, hzR⟩)
  have hind : Indep G ((A \ cup R).erase u ∪ {z}) := by
    rw [union_comm, ← insert_eq]
    exact (hC.hA.indep.mono ((erase_subset _ _).trans sdiff_subset)).insert_of
      (hC.priv_no_adj hu hz)
  rcases hC.hG.extension hC.adm.1 hC.adm.2.2 (erase_subset u _)
    ((disjoint_sdiff_cup A R).mono_left (erase_subset _ _)) (disjoint_singleton_left.mpr hzR)
    (by simp) (disjoint_singleton_right.mpr (priv_notMem_erase hz)) hind 0 (by decide) with
    ⟨J,hJ,hc,sub⟩ | ⟨S,hS,hs,hsum⟩
  · rw [card_singleton,card_erase_of_mem hu] at hc
    have := card_pos.mpr ⟨u,hu⟩
    have := hC.card_split
    obtain ⟨ub,q,-⟩ := hC.compare hu hz hzu hzB hJ (by omega)
      (sub (mem_union_right _ (mem_singleton_self _))) (subset_union_left.trans sub)
    exact (better ub).not_ge q |>.elim
  · simp only [sum_singleton, ite_true, Nat.zero_add, Nat.mul_one] at hsum
    exact ⟨S,hS,hs,hsum⟩

/-- **Lemma 7(c).** If `P_u` is a clique, it has fewer than `m - g` vertices. -/
theorem priv_clique {u : V} (hu : u ∈ A \ cup R)
    (hcl : ∀ a ∈ priv G (A \ cup R) R u, ∀ b ∈ priv G (A \ cup R) R u, a ≠ b → G.Adj a b) :
    (priv G (A \ cup R) R u).card < m - g := by
  by_contra hlt
  obtain ⟨Z, hZ, hPZ⟩ := exists_big (m := m) (g := g) hcl (not_lt.mp hlt)
  obtain ⟨huA, huR⟩ := mem_sdiff.mp hu
  have huZ : u ∈ Z := hPZ (mem_priv.mpr ⟨huR, Or.inl rfl⟩)
  have hZR : Z ∉ R := fun h => huR (mem_cup.mpr ⟨Z, h, huZ⟩)
  have hsub : A \ cup (insert Z R) ⊆ (A \ cup R).erase u := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hx
    refine mem_erase.mpr ⟨?_, mem_sdiff.mpr ⟨h1, fun h => h2 (cup_mono (subset_insert _ _) h)⟩⟩
    rintro rfl
    exact h2 (mem_cup.mpr ⟨Z, mem_insert_self _ _, huZ⟩)
  have hadm : Adm G m g A (insert Z R) := by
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

end Choice
end BK9
