import BK9.Descent
import BK9.Partial

/-!
# Independence with a degree gap of g

For m ≥ 5g + 3 and g ≥ 1 the degree cap is m + g and the clique cap is m.
In a smallest failure of n ≤ mα the common-neighbour and external-degree
bounds agree at 2g + 1 for maximal cliques of order at least m - g.
-/

open Finset

namespace BK9

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m g : ℕ}

/-- A smallest failure of the gap bound. -/
structure MinFail (G : SimpleGraph V) [DecidableRel G.Adj] (m g : ℕ) : Prop where
  hm : 5 * g + 3 ≤ m
  hg : 1 ≤ g
  deg : ∀ v, G.degree v ≤ m + g
  cf : G.CliqueFree (m + 1)
  ind : ∀ R : Finset V, R ≠ univ → ∃ J ⊆ R, Indep G J ∧ R.card ≤ m * J.card
  fail : ∀ J, Indep G J → m * J.card < Fintype.card V

/-- A maximal clique with at least `m - g` vertices. -/
structure Big (G : SimpleGraph V) (m g : ℕ) (Z : Finset V) : Prop where
  clique : ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → G.Adj a b
  maximal : ∀ v ∉ Z, ∃ z ∈ Z, ¬ G.Adj v z
  large : m - g ≤ Z.card

namespace MinFail

variable (hG : MinFail G m g)
include hG

theorem card_eq {A : Finset V} (hA : MaxIndep G A) : Fintype.card V = m * A.card + 1 := by
  have h0 := hG.fail ∅ (fun a ha => absurd ha (notMem_empty a))
  have hA1 := hG.fail A hA.indep
  obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨J, -, hJ, hc⟩ := hG.ind (univ.erase v) (fun h => notMem_erase v univ (by rw [h]; exact mem_univ v))
  rw [card_erase_of_mem (mem_univ v), card_univ] at hc
  have := Nat.mul_le_mul_left m (hA.maximum J hJ)
  omega

/-- **Fact 1.** Two nonadjacent vertices have at most `2g + 1` common neighbours. -/
theorem common_le {x y : V} (hxy : x ≠ y) (hadj : ¬ G.Adj x y) :
    (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 2 * g + 1 := by
  obtain ⟨A, hA⟩ := exists_maxIndep G
  have hn := hG.card_eq hA
  set cx := insert x (G.neighborFinset x) with hcx
  set cy := insert y (G.neighborFinset y) with hcy
  have h1 : cx.card ≤ m + g + 1 := by
    rw [hcx]
    have := card_insert_le x (G.neighborFinset x)
    rw [G.card_neighborFinset_eq_degree] at this
    have := hG.deg x
    omega
  have h2 : cy.card ≤ m + g + 1 := by
    rw [hcy]
    have := card_insert_le y (G.neighborFinset y)
    rw [G.card_neighborFinset_eq_degree] at this
    have := hG.deg y
    omega
  have hR : univ \ (cx ∪ cy) ≠ univ := by
    intro h
    have : x ∈ univ \ (cx ∪ cy) := by rw [h]; exact mem_univ x
    exact (mem_sdiff.mp this).2 (mem_union_left _ (mem_insert_self _ _))
  obtain ⟨J, hJR, hJ, hc⟩ := hG.ind _ hR
  have out : ∀ u ∈ J, u ∉ cx ∧ u ∉ cy := by
    intro u hu
    have := (mem_sdiff.mp (hJR hu)).2
    exact ⟨fun h => this (mem_union_left _ h), fun h => this (mem_union_right _ h)⟩
  have hyJ : y ∉ J := fun h => (out y h).2 (mem_insert_self _ _)
  have hxJ : x ∉ insert y J := by
    intro h
    rcases mem_insert.mp h with h | h
    · exact hxy h
    · exact (out x h).1 (mem_insert_self _ _)
  have hyJ' : Indep G (insert y J) := hJ.insert_of fun u hu h =>
    (out u hu).2 (mem_insert_of_mem ((G.mem_neighborFinset y u).mpr h))
  have hxJ' : Indep G (insert x (insert y J)) := hyJ'.insert_of fun u hu h => by
    rcases mem_insert.mp hu with rfl | hu
    · exact hadj h
    · exact (out u hu).1 (mem_insert_of_mem ((G.mem_neighborFinset x u).mpr h))
  have h3 := hA.maximum _ hxJ'
  rw [card_insert_of_notMem hxJ, card_insert_of_notMem hyJ] at h3
  have h4 := Nat.mul_le_mul_left m h3
  have h5 : m * (J.card + 1 + 1) = m * J.card + 2 * m := by ring
  have h6 := card_union_add_card_inter cx cy
  have hprivSize : (univ \ (cx ∪ cy)).card + (cx ∪ cy).card = Fintype.card V := by
    rw [card_sdiff_add_card_eq_card (subset_univ _), card_univ]
  have htight : (G.neighborFinset x ∩ G.neighborFinset y).card ≤ (cx ∩ cy).card :=
    card_le_card (inter_subset_inter (subset_insert _ _) (subset_insert _ _))
  omega

omit [DecidableEq V] in
theorem big_card_le {Z : Finset V} (hZ : Big G m g Z) : Z.card ≤ m := by
  by_contra hlt
  refine (hG.cf.mono (show m + 1 ≤ Z.card by omega)) Z ⟨?_, rfl⟩
  intro a ha b hb hab
  exact hZ.clique a ha b hb hab

/-- **Fact 2(a).** A vertex outside a maximal clique has at most `2g + 1` neighbours in it. -/
theorem degIn_big_le {Z : Finset V} (hZ : Big G m g Z) {v : V} (hv : v ∉ Z) : degIn G Z v ≤ 2 * g + 1 := by
  obtain ⟨z, hz, hvz⟩ := hZ.maximal v hv
  have hne : v ≠ z := fun h => hv (h ▸ hz)
  refine (card_le_card ?_).trans (hG.common_le hne hvz)
  intro u hu
  obtain ⟨huZ, hvu⟩ := mem_anchors.mp hu
  have huz : z ≠ u := fun h => hvz (h ▸ hvu)
  exact mem_inter.mpr ⟨(G.mem_neighborFinset v u).mpr hvu,
    (G.mem_neighborFinset z u).mpr (hZ.clique z hz u huZ huz)⟩

/-- A vertex of a clique `Z` has at most `m + g + 1 - |Z|` neighbours outside `Z`. -/
theorem out_le {Z : Finset V} (hZ : Big G m g Z) {v : V} (hv : v ∈ Z) :
    (G.neighborFinset v \ Z).card + Z.card ≤ m + g + 1 := by
  have h1 : Z.erase v ⊆ G.neighborFinset v ∩ Z := by
    intro u hu
    obtain ⟨h1, h2⟩ := mem_erase.mp hu
    exact mem_inter.mpr ⟨(G.mem_neighborFinset v u).mpr (hZ.clique v hv u h2 h1.symm), h2⟩
  have h2 := card_le_card h1
  rw [card_erase_of_mem hv] at h2
  have h3 := card_inter_add_card_sdiff (G.neighborFinset v) Z
  rw [G.card_neighborFinset_eq_degree] at h3
  have := hG.deg v
  omega

/-- **Fact 2(b).** Different big cliques are disjoint.  This is the first step that fails at
`Δ = 8` (that is, `m = 7`). -/
theorem big_disjoint {Z Z' : Finset V} (hZ : Big G m g Z) (hZ' : Big G m g Z') (hne : Z ≠ Z') :
    Disjoint Z Z' := by
  rw [Finset.disjoint_left]
  intro u hu hu'
  have hnot : ¬ Z' ⊆ Z := by
    intro hsub
    apply hne
    refine Subset.antisymm ?_ hsub
    intro v hv
    by_contra hv'
    obtain ⟨z, hz, hvz⟩ := hZ'.maximal v hv'
    exact hvz (hZ.clique v hv z (hsub hz) (fun h => hv' (h ▸ hz)))
  obtain ⟨z', hz', hz'Z⟩ := not_subset.mp hnot
  have h1 : (Z ∩ Z').card ≤ 2 * g + 1 := by
    refine (card_le_card ?_).trans (hG.degIn_big_le hZ hz'Z)
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_inter.mp hx
    exact mem_anchors.mpr ⟨hx1, hZ'.clique z' hz' x hx2 (fun h => hz'Z (h ▸ hx1))⟩
  have h2 : (Z ∪ Z').card ≤ m + g + 1 := by
    have hsub : Z ∪ Z' ⊆ insert u (G.neighborFinset u) := by
      intro x hx
      by_cases hxu : x = u
      · exact hxu ▸ mem_insert_self _ _
      · refine mem_insert_of_mem ((G.mem_neighborFinset u x).mpr ?_)
        rcases mem_union.mp hx with h | h
        · exact hZ.clique u hu x h (Ne.symm hxu)
        · exact hZ'.clique u hu' x h (Ne.symm hxu)
    have h3 := card_le_card hsub
    have h4 := card_insert_le u (G.neighborFinset u)
    rw [G.card_neighborFinset_eq_degree] at h4
    have := hG.deg u
    omega
  have h3 := card_union_add_card_inter Z Z'
  have := hZ.large
  have := hZ'.large
  have := hG.hm
  have := hG.hg
  omega

omit [DecidableRel G.Adj] hG in
/-- **Fact 2(c).** A clique with at least `m - g` vertices lies in a big clique. -/
theorem _root_.BK9.exists_big {K : Finset V} (hK : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj a b)
    (hc : m - g ≤ K.card) : ∃ Z, Big G m g Z ∧ K ⊆ Z := by
  classical
  obtain ⟨Z, hZ, hmax⟩ := (univ.filter fun Z : Finset V =>
      K ⊆ Z ∧ ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → G.Adj a b).exists_max_image card
    ⟨K, mem_filter.mpr ⟨mem_univ _, Subset.rfl, hK⟩⟩
  obtain ⟨-, hKZ, hcl⟩ := mem_filter.mp hZ
  refine ⟨Z, ⟨hcl, ?_, hc.trans (card_le_card hKZ)⟩, hKZ⟩
  intro v hv
  by_contra hno
  push Not at hno
  have := hmax (insert v Z) (mem_filter.mpr ⟨mem_univ _, hKZ.trans (subset_insert _ _), by
    intro a ha b hb hab
    rcases mem_insert.mp ha with h1 | h1 <;> rcases mem_insert.mp hb with h2 | h2
    · exact absurd (h1.trans h2.symm) hab
    · exact h1 ▸ hno b h2
    · exact h2 ▸ (hno a h1).symm
    · exact hcl a h1 b h2 hab⟩)
  rw [card_insert_of_notMem hv] at this
  omega

/-! ### The extension lemma -/

/-- The union of a family of cliques. -/
abbrev _root_.BK9.cup (R : Finset (Finset V)) : Finset V := R.biUnion id

omit [Fintype V] hG in
theorem _root_.BK9.mem_cup {R : Finset (Finset V)} {v : V} : v ∈ cup R ↔ ∃ Z ∈ R, v ∈ Z := by
  simp [cup]

omit [Fintype V] hG in
theorem _root_.BK9.cup_mono {R S : Finset (Finset V)} (h : R ⊆ S) : cup R ⊆ cup S :=
  biUnion_subset_biUnion_of_subset_left _ h

theorem degIn_cup_le {S : Finset (Finset V)} (hS : ∀ Z ∈ S, Big G m g Z) {x : V} (hx : x ∉ cup S) :
    degIn G (cup S) x ≤ (2 * g + 1) * S.card := by
  have hsub : anchors G (cup S) x ⊆ S.biUnion fun Z => anchors G Z x := by
    intro u hu
    obtain ⟨h1, h2⟩ := mem_anchors.mp hu
    obtain ⟨Z, hZ, huZ⟩ := mem_cup.mp h1
    exact mem_biUnion.mpr ⟨Z, hZ, mem_anchors.mpr ⟨huZ, h2⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  have : ∀ Z ∈ S, (anchors G Z x).card ≤ 2 * g + 1 := fun Z hZ =>
    hG.degIn_big_le (hS Z hZ) (fun h => hx (mem_cup.mpr ⟨Z, hZ, h⟩))
  have := sum_le_card_nsmul S _ (2 * g + 1) this
  simpa [mul_comm] using this

omit [Fintype V] [DecidableEq V] hG in
/-- In the extension count the excess sizes of both the original clique
and its available set contribute. -/
def _root_.BK9.surplus (G : SimpleGraph V) [DecidableRel G.Adj]
    (m g : ℕ) (A' Z : Finset V) : ℕ :=
  (Z.card - (m - g)) + ((Z.filter fun z => ∀ u ∈ A', ¬ G.Adj z u).card - (m - g))

/-- The number of contacts splits over disjoint big cliques. -/
theorem split_contacts {S : Finset (Finset V)} (hS : ∀ Z ∈ S, Big G m g Z) (x : V) :
    degIn G (cup S) x = ∑ Z ∈ S, degIn G Z x := by
  have eq : anchors G (cup S) x = S.biUnion fun Z => anchors G Z x := by
    ext z
    simp only [mem_anchors, mem_biUnion]
    grind
  unfold degIn
  rw [eq, card_biUnion]
  intro Z hZ T hT n
  exact (hG.big_disjoint (hS _ hZ) (hS _ hT) n).mono (filter_subset _ _) (filter_subset _ _)

/-- Extend an independent set by representatives, allowing zero or one omission.
For a full transversal the obstruction pays the surplus of every class. -/
theorem extension {R : Finset (Finset V)} {A' A₀ X : Finset V} (hR : ∀ Z ∈ R, Big G m g Z)
    (hV : ∀ Z ∈ R, m - g ≤ (Z.filter fun z => ∀ u ∈ A', ¬ G.Adj z u).card)
    (hA₀ : A₀ ⊆ A') (hA₀R : Disjoint A₀ (cup R)) (hXR : Disjoint X (cup R))
    (hX : X.card ≤ 2) (hdis : Disjoint A₀ X) (hind : Indep G (A₀ ∪ X))
    (k : ℕ) (hk : k ≤ 1) :
    (∃ J, Indep G J ∧ A₀.card + X.card + R.card ≤ J.card + k ∧ A₀ ∪ X ⊆ J) ∨
    ∃ S ⊆ R, 2 ≤ S.card ∧
      (m - 5 * g - 2) * S.card + (4 * g + 2) * (k + 1) +
        (if k = 0 then ∑ Z ∈ S, surplus G m g A' Z else 0) ≤
        ∑ x ∈ X, degIn G (cup S) x := by
  classical
  have uniq : ∀ Z ∈ R, ∀ Z' ∈ R, ∀ u, u ∈ Z → u ∈ Z' → Z = Z' := by
    intro Z hZ Z' hZ' u h1 h2
    by_contra hne
    exact Finset.disjoint_left.mp (hG.big_disjoint (hR Z hZ) (hR Z' hZ') hne) h1 h2
  let W : Finset V → Finset V := fun Z => Z.filter fun z => ∀ u ∈ A', ¬ G.Adj z u
  let C : Finset V → Finset V := fun Z => (W Z).filter fun z => ∀ x ∈ X, ¬ G.Adj z x
  have hCZ : ∀ Z, C Z ⊆ Z := fun Z => (filter_subset _ _).trans (filter_subset _ _)
  let E : Finset (Sym2 V) := univ.filter fun e => e ∈ G.edgeSet ∧ ¬ ∃ Z ∈ R, ∀ x ∈ e, x ∈ Z
  have hE : ∀ a b, s(a, b) ∈ E ↔ G.Adj a b ∧ ¬ ∃ Z ∈ R, a ∈ Z ∧ b ∈ Z := by
    intro a b
    simp only [E, mem_filter, mem_univ, true_and, SimpleGraph.mem_edgeSet, Sym2.mem_iff,
      forall_eq_or_imp, forall_eq]
  have ne : Nonempty V := by
    have h0 := hG.fail ∅ (fun a ha => absurd ha (notMem_empty a))
    exact Fintype.card_pos_iff.mp (by omega)
  have dis : ∀ Z ∈ R, ∀ T ∈ R, Z ≠ T → Disjoint (C Z) (C T) :=
    fun Z hz T ht n => (hG.big_disjoint (hR _ hz) (hR _ ht) n).mono (hCZ Z) (hCZ T)
  have cross : ∀ Z ∈ R, ∀ a ∈ C Z, ∀ b ∈ C Z, s(a,b) ∉ E :=
    fun Z hz a ha b hb h => ((hE a b).mp h).2 ⟨Z,hz,hCZ Z ha,hCZ Z hb⟩
  have cases :
      (∃ Q ⊆ R, R.card ≤ Q.card + k ∧ ∃ f, Transversal Q C E f) ∨
      ∃ S ⊆ R, S.Nonempty ∧ ∃ Y ⊆ S.biUnion C, Y.card + 2 * (k+1) ≤ 2 * S.card ∧
        (∀ Z ∈ S, ∀ u ∈ C Z, ∃ y ∈ Y, s(u,y) ∈ E) ∧
        (k = 0 → 2 ≤ S.card → ∀ Z ∈ S, ∃ y ∈ Y, y ∈ C Z) := by
    rcases k with _|k
    · by_cases ht : ∃ f, Transversal R C E f
      · exact .inl ⟨R,Subset.rfl,le_rfl,ht⟩
      obtain ⟨S,hs,pos,Y,sub,cy,dom,hit⟩ := exists_dominated R C E dis cross ht
      have := card_pos.mpr pos
      exact .inr ⟨S,hs,pos,Y,sub,by omega,dom,fun _ => hit⟩
    · have : k = 0 := by omega
      subst k
      rcases partial_or_dominated R C E dis cross with yes | ⟨S,hs,pos,Y,sub,cy,dom⟩
      · exact .inl yes
      · exact .inr ⟨S,hs,card_pos.mp (by omega),Y,sub,cy,dom,by simp⟩
  rcases cases with ⟨Q,hQ,hsize,f,hf1,hf2⟩ | ⟨S,hSR,hSne,Y,hY1,hY2,hY3,hY4⟩
  · left
    have hfZ : ∀ Z ∈ Q, f Z ∈ Z := fun Z hZ => hCZ Z (hf1 Z hZ)
    have hfA : ∀ Z ∈ Q, ∀ u ∈ A₀ ∪ X, ¬ G.Adj (f Z) u := by
      intro Z hZ u hu
      have h1 := mem_filter.mp (hf1 Z hZ)
      rcases mem_union.mp hu with h | h
      · exact (mem_filter.mp h1.1).2 u (hA₀ h)
      · exact h1.2 u h
    have hinj : Set.InjOn f (Q : Set (Finset V)) := by
      intro Z hZ Z' hZ' heq
      exact uniq Z (hQ hZ) Z' (hQ hZ') (f Z) (hfZ Z hZ) (heq ▸ hfZ Z' hZ')
    have hTsub : Q.image f ⊆ cup Q := by
      intro x hx
      obtain ⟨Z, hZ, rfl⟩ := mem_image.mp hx
      exact mem_cup.mpr ⟨Z, hZ, hfZ Z hZ⟩
    have hdT : Disjoint (A₀ ∪ X) (Q.image f) :=
      (disjoint_union_left.mpr ⟨hA₀R, hXR⟩).mono_right (hTsub.trans (cup_mono hQ))
    refine ⟨(A₀ ∪ X) ∪ Q.image f, ?_, ?_, subset_union_left⟩
    · intro a ha b hb hab
      rcases mem_union.mp ha with h1 | h1 <;> rcases mem_union.mp hb with h2 | h2
      · exact hind a h1 b h2 hab
      · obtain ⟨Z, hZ, rfl⟩ := mem_image.mp h2
        exact hfA Z hZ a h1 hab.symm
      · obtain ⟨Z, hZ, rfl⟩ := mem_image.mp h1
        exact hfA Z hZ b h2 hab
      · obtain ⟨Z, hZ, rfl⟩ := mem_image.mp h1
        obtain ⟨Z', hZ', rfl⟩ := mem_image.mp h2
        refine hf2 Z hZ Z' hZ' ((hE _ _).mpr ⟨hab, ?_⟩)
        rintro ⟨Y, hY, e1, e2⟩
        have h3 := uniq Z (hQ hZ) Y hY _ (hfZ Z hZ) e1
        have h4 := uniq Z' (hQ hZ') Y hY _ (hfZ Z' hZ') e2
        exact hab.ne (by rw [h3, h4])
    · rw [card_union_of_disjoint hdT, card_union_of_disjoint hdis, card_image_of_injOn hinj]
      omega
  · right
    have hspos : 0 < S.card := card_pos.mpr hSne
    -- neighbours of a dominating vertex outside its own clique
    let out : V → Finset V := fun d => (G.neighborFinset d).filter fun u => ¬ ∃ Z ∈ R, d ∈ Z ∧ u ∈ Z
    have hcov : S.biUnion W ⊆ (X.biUnion fun x => anchors G (cup S) x) ∪ Y.biUnion out := by
      intro u hu
      obtain ⟨Z, hZ, huZ⟩ := mem_biUnion.mp hu
      have huZ' : u ∈ Z := (mem_filter.mp huZ).1
      by_cases hux : ∀ x ∈ X, ¬ G.Adj u x
      · obtain ⟨y, hy, hm⟩ := hY3 Z hZ u (mem_filter.mpr ⟨huZ, hux⟩)
        obtain ⟨hadj, hno⟩ := (hE u y).mp hm
        refine mem_union_right _ (mem_biUnion.mpr ⟨y, hy, mem_filter.mpr
          ⟨(G.mem_neighborFinset y u).mpr hadj.symm, ?_⟩⟩)
        rintro ⟨Z', hZ', h1, h2⟩
        exact hno ⟨Z', hZ', h2, h1⟩
      · push Not at hux
        obtain ⟨x, hx, hadj⟩ := hux
        exact mem_union_left _ (mem_biUnion.mpr ⟨x, hx, mem_anchors.mpr
          ⟨mem_cup.mpr ⟨Z, hZ, huZ'⟩, hadj.symm⟩⟩)
    have hlow : S.card * (m - g) + (∑ Z ∈ S, ((W Z).card - (m-g))) = (S.biUnion W).card := by
      rw [card_biUnion (fun Z hZ Z' hZ' hne' =>
        (hG.big_disjoint (hR Z (hSR hZ)) (hR Z' (hSR hZ')) hne').mono (filter_subset _ _)
          (filter_subset _ _)), ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
      exact sum_congr rfl fun Z hZ => Nat.add_sub_of_le (hV Z (hSR hZ))
    have hup : (S.biUnion W).card ≤ ∑ x ∈ X, degIn G (cup S) x + ∑ d ∈ Y, (out d).card :=
      (card_le_card hcov).trans ((card_union_le _ _).trans
        (Nat.add_le_add card_biUnion_le card_biUnion_le))
    have hout : ∀ y ∈ Y, ∀ Z ∈ S, y ∈ Z →
        (out y).card + (Z.card - (m-g)) ≤ 2 * g + 1 := by
      intro y _ Z hZ hyZ
      have h1 : (out y).card ≤ (G.neighborFinset y \ Z).card := by
        refine card_le_card ?_
        intro u hu
        obtain ⟨h1,h2⟩ := mem_filter.mp hu
        exact mem_sdiff.mpr ⟨h1, fun h => h2 ⟨Z, hSR hZ, hyZ, h⟩⟩
      have := (hR Z (hSR hZ)).large
      have := hG.out_le (hR Z (hSR hZ)) hyZ
      have := hG.hm
      omega
    have hs2 : 2 ≤ S.card := by
      by_contra hlt
      have hs1 : S.card = 1 := by omega
      have hY0 : Y = ∅ := card_eq_zero.mp (by omega)
      rw [hY0, sum_empty] at hup
      rw [hs1] at hlow
      have h3 : ∑ x ∈ X, degIn G (cup S) x ≤ X.card * (2 * g + 1) := by
        have := sum_le_card_nsmul X (fun x => degIn G (cup S) x) (2 * g + 1) (by
          intro x hx
          have := hG.degIn_cup_le (fun Z hZ => hR Z (hSR hZ))
            (fun h => Finset.disjoint_left.mp hXR hx (cup_mono hSR h))
          rw [hs1, mul_one] at this
          exact this)
        simpa using this
      have := hG.hm
      have := hG.hg
      have := Nat.mul_le_mul_right (2 * g + 1) hX
      omega
    let rem := fun y => 2*g+1 - (out y).card
    have bound : (∑ y ∈ Y, (out y).card) + (∑ y ∈ Y, rem y) ≤ (2*g+1) * Y.card := by
      rw [← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro y hy
      obtain ⟨Z,hZ,hyZ⟩ := mem_biUnion.mp (hY1 hy)
      have := hout y hy Z hZ (hCZ Z hyZ)
      unfold rem
      omega
    have save : (if k = 0 then ∑ Z ∈ S, surplus G m g A' Z else 0) ≤
        (∑ y ∈ Y, rem y) + (∑ Z ∈ S, ((W Z).card - (m-g))) := by
      split_ifs with full
      · choose! f hf hfZ using hY4 full hs2
        have inj : Set.InjOn f (S : Set (Finset V)) :=
          fun Z hZ T hT e => uniq Z (hSR hZ) T (hSR hT) _ (hCZ Z (hfZ Z hZ))
            (e.symm ▸ hCZ T (hfZ T hT))
        have sub : S.image f ⊆ Y := by
          intro y hy
          obtain ⟨Z,hZ,rfl⟩ := mem_image.mp hy
          exact hf Z hZ
        unfold surplus
        rw [sum_add_distrib]
        refine Nat.add_le_add_right ?_ _
        refine le_trans ?_ (sum_le_sum_of_subset (f := rem) sub)
        rw [sum_image inj]
        apply sum_le_sum
        intro Z hZ
        have := hout _ (hf Z hZ) Z hZ (hCZ Z (hfZ Z hZ))
        unfold rem
        omega
      · omega
    refine ⟨S, hSR, hs2, ?_⟩
    have := hG.hm
    have eq : S.card * (m - g) =
        (m - 5 * g - 2) * S.card + (2 * g + 1) * (2 * S.card) := by
      rw [show m - g = m - 5 * g - 2 + (2 * g + 1) * 2 by omega]
      ring
    rw [eq] at hlow
    have hy := Nat.mul_le_mul_left (2*g+1) hY2
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_two, show 2*g+1+(2*g+1) = 4*g+2 by omega] at hy
    omega

end MinFail

end BK9
