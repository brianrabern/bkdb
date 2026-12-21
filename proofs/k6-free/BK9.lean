import BK9.Reference
import BK9.FiveColours

/-!
# From the hypergraph matching theorem to its form for graphs

`Hyper.HyperMatching V` is the matching lemma for hypergraphs on `V`.  `MatchingTheorem G` is the
same lemma stated for the induced subgraphs `G[J]` of a simple graph.  This file proves that the
first gives the second (`matchingTheorem_of_hyper`), by reading `G[J]` as the family `edgeFam G J`
of its edges, each a two-element set, and translating every notion:

* `hcol_edgeFam_iff`: colourings (`HCol` against `ColOn`);
* `del_edgeFam`: deleting a vertex (`del` against `Finset.erase`);
* `hdeg_edgeFam`: degrees (`hdeg` against `degIn`);
* `rem_edgeFam_iff`: removable vertices (`Rem` against `removable`);
* `oadj_edgeFam_iff`: adjacency (`OAdj` against `G.Adj` inside `J`);
* `isNClique_of_oclique_edgeFam`: six-cliques (`OClique` against `IsNClique`).
-/

open Finset

namespace BK9.K6Free

open BK9.Hyper

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The edges of `G[J]` as a family of two-element sets. -/
def edgeFam (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V) : Finset (Finset V) :=
  ((J ×ˢ J).filter fun p => G.Adj p.1 p.2).image fun p => {p.1, p.2}

omit [DecidableRel G.Adj] in
/-- Two equal pairs agree up to order. -/
theorem pair_eq_pair_cases {u v a b : V} (h : ({u, v} : Finset V) = {a, b}) :
    (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  have hu : u ∈ ({a, b} : Finset V) := by rw [← h]; simp
  have hv : v ∈ ({a, b} : Finset V) := by rw [← h]; simp
  have ha : a ∈ ({u, v} : Finset V) := by rw [h]; simp
  have hb : b ∈ ({u, v} : Finset V) := by rw [h]; simp
  simp only [mem_insert, mem_singleton] at hu hv ha hb
  rcases hu with h1 | h1 <;> rcases hv with h2 | h2 <;> rcases ha with h3 | h3 <;>
    rcases hb with h4 | h4 <;> grind

theorem mem_edgeFam {J : Finset V} {e : Finset V} :
    e ∈ edgeFam G J ↔ ∃ u ∈ J, ∃ v ∈ J, G.Adj u v ∧ e = {u, v} := by
  simp only [edgeFam, mem_image, mem_filter, mem_product, Prod.exists]
  constructor
  · rintro ⟨u, v, ⟨⟨hu, hv⟩, huv⟩, rfl⟩
    exact ⟨u, hu, v, hv, huv, rfl⟩
  · rintro ⟨u, hu, v, hv, huv, rfl⟩
    exact ⟨u, v, ⟨⟨hu, hv⟩, huv⟩, rfl⟩

/-- A pair is an edge of the family exactly when it is an edge of `G[J]`. -/
theorem pair_mem_edgeFam {J : Finset V} {u v : V} :
    ({u, v} : Finset V) ∈ edgeFam G J ↔ u ∈ J ∧ v ∈ J ∧ G.Adj u v := by
  rw [mem_edgeFam]
  constructor
  · rintro ⟨a, ha, b, hb, hab, he⟩
    rcases pair_eq_pair_cases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ha, hb, hab⟩
    · exact ⟨hb, ha, hab.symm⟩
  · rintro ⟨hu, hv, huv⟩
    exact ⟨u, hu, v, hv, huv, rfl⟩

/-- Every edge of the family has two vertices. -/
theorem wf_edgeFam (J : Finset V) : WF (edgeFam G J) := by
  intro e he
  obtain ⟨u, -, v, -, huv, rfl⟩ := mem_edgeFam.mp he
  rw [card_pair (G.ne_of_adj huv)]

/-- A colouring of the family is a proper colouring of `G[J]`. -/
theorem colOn_of_hcol_edgeFam {J : Finset V} {k : ℕ} (h : HCol (edgeFam G J) k) :
    ColOn G J k := by
  obtain ⟨c, hc1, hc2⟩ := h
  refine ⟨c, fun v _ => hc1 v, ?_⟩
  intro u hu v hv huv heq
  obtain ⟨a, ha, b, hb, hab⟩ := hc2 {u, v} (pair_mem_edgeFam.mpr ⟨hu, hv, huv⟩)
  simp only [mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact hab rfl
  · exact hab heq
  · exact hab heq.symm
  · exact hab rfl

/-- A proper colouring of `G[J]` is a colouring of the family. -/
theorem hcol_edgeFam_of_colOn {J : Finset V} {k : ℕ} (hk : 0 < k) (h : ColOn G J k) :
    HCol (edgeFam G J) k := by
  obtain ⟨c, hc1, hc2⟩ := h
  refine ⟨fun v => if v ∈ J then c v else 0, ?_, ?_⟩
  · intro v
    by_cases hv : v ∈ J
    · simp only [hv, ite_true]
      exact hc1 v hv
    · simp only [hv, ite_false]
      exact hk
  · intro e he
    obtain ⟨u, hu, v, hv, huv, rfl⟩ := mem_edgeFam.mp he
    refine ⟨u, by simp, v, by simp, ?_⟩
    simp only [hu, hv, ite_true]
    exact hc2 u hu v hv huv

/-- Colourings of the family are the proper colourings of `G[J]`. -/
theorem hcol_edgeFam_iff {J : Finset V} {k : ℕ} (hk : 0 < k) :
    HCol (edgeFam G J) k ↔ ColOn G J k :=
  ⟨colOn_of_hcol_edgeFam, hcol_edgeFam_of_colOn hk⟩

/-- Deleting a vertex of the family is deleting it from `J`. -/
theorem del_edgeFam (J : Finset V) (v : V) :
    del (edgeFam G J) v = edgeFam G (J.erase v) := by
  ext e
  rw [mem_del, mem_edgeFam, mem_edgeFam]
  constructor
  · rintro ⟨⟨a, ha, b, hb, hab, rfl⟩, hv⟩
    simp only [mem_insert, mem_singleton, not_or] at hv
    exact ⟨a, mem_erase.mpr ⟨fun h => hv.1 h.symm, ha⟩,
      b, mem_erase.mpr ⟨fun h => hv.2 h.symm, hb⟩, hab, rfl⟩
  · rintro ⟨a, ha, b, hb, hab, rfl⟩
    refine ⟨⟨a, (mem_erase.mp ha).2, b, (mem_erase.mp hb).2, hab, rfl⟩, ?_⟩
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun h => (mem_erase.mp ha).1 h.symm, fun h => (mem_erase.mp hb).1 h.symm⟩

/-- The edges of the family through a vertex of `J` are its pairs with its neighbours in `J`. -/
theorem filter_mem_edgeFam {J : Finset V} {v : V} (hv : v ∈ J) :
    (edgeFam G J).filter (fun e => v ∈ e) = (anchors G J v).image fun u => {v, u} := by
  ext e
  simp only [mem_filter, mem_image, mem_anchors]
  constructor
  · rintro ⟨he, hve⟩
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := mem_edgeFam.mp he
    simp only [mem_insert, mem_singleton] at hve
    rcases hve with rfl | rfl
    · exact ⟨b, ⟨hb, hab⟩, rfl⟩
    · exact ⟨a, ⟨ha, hab.symm⟩, pair_comm _ _⟩
  · rintro ⟨u, ⟨hu, hvu⟩, rfl⟩
    exact ⟨pair_mem_edgeFam.mpr ⟨hv, hu, hvu⟩, by simp⟩

/-- The degree in the family is the number of neighbours in `J`. -/
theorem hdeg_edgeFam {J : Finset V} {v : V} (hv : v ∈ J) :
    hdeg (edgeFam G J) v = degIn G J v := by
  unfold hdeg degIn
  rw [filter_mem_edgeFam hv]
  apply card_image_of_injOn
  intro a ha b hb hab
  have ha' : G.Adj v a := (mem_anchors.mp (mem_coe.mp ha)).2
  have hb' : G.Adj v b := (mem_anchors.mp (mem_coe.mp hb)).2
  rcases pair_eq_pair_cases hab with ⟨-, h⟩ | ⟨h, -⟩
  · exact h
  · exact absurd h (G.ne_of_adj hb')

/-- When `G[J]` is not 5-colourable, the removable vertices of the family are those of `G[J]`. -/
theorem rem_edgeFam_iff {J : Finset V} (hJ : ¬ ColOn G J 5) {v : V} :
    Rem (edgeFam G J) 5 v ↔ v ∈ J ∧ ColOn G (J.erase v) 5 := by
  unfold Rem
  rw [del_edgeFam, hcol_edgeFam_iff (by norm_num)]
  constructor
  · intro h
    refine ⟨?_, h⟩
    by_contra hv
    rw [erase_eq_of_notMem hv] at h
    exact hJ h
  · exact fun h => h.2

/-- Adjacency in the family is adjacency in `G[J]`. -/
theorem oadj_edgeFam_iff {J : Finset V} {u v : V} :
    OAdj (edgeFam G J) u v ↔ u ∈ J ∧ v ∈ J ∧ G.Adj u v := by
  unfold OAdj
  rw [pair_mem_edgeFam]
  exact ⟨fun h => h.2, fun h => ⟨G.ne_of_adj h.2.2, h⟩⟩

/-- A six-clique of the family is a `K₆` of `G[J]`. -/
theorem isNClique_of_oclique_edgeFam {J Q : Finset V} (hcard : Q.card = 6)
    (hQ : OClique (edgeFam G J) Q) : Q ⊆ J ∧ G.IsNClique 6 Q := by
  refine ⟨?_, ⟨?_, hcard⟩⟩
  · intro u hu
    obtain ⟨v, hv, hvu⟩ := exists_mem_ne (by omega : 1 < Q.card) u
    exact (pair_mem_edgeFam.mp (hQ u hu v hv hvu.symm)).1
  · intro u hu v hv huv
    exact (pair_mem_edgeFam.mp (hQ u (mem_coe.mp hu) v (mem_coe.mp hv) huv)).2.2

/-- The hypergraph form of the matching lemma gives its form for induced subgraphs of a graph. -/
theorem matchingTheorem_of_hyper (h : HyperMatching V) : MatchingTheorem G := by
  intro J hJ hne hdeg6 hmatch
  have hhigh : ∀ v, Rem (edgeFam G J) 5 v → hdeg (edgeFam G J) v = 6 → v ∈ highs G J := by
    intro v hv hv6
    obtain ⟨hvJ, hvc⟩ := (rem_edgeFam_iff hJ).mp hv
    rw [hdeg_edgeFam hvJ] at hv6
    exact mem_highs.mpr ⟨hvJ, hvc, hv6⟩
  have h1 : ∃ v, Rem (edgeFam G J) 5 v := by
    obtain ⟨v, hv⟩ := hne
    exact ⟨v, (rem_edgeFam_iff hJ).mpr (mem_removable.mp hv)⟩
  have h2 : ∀ v, Rem (edgeFam G J) 5 v → hdeg (edgeFam G J) v ≤ 6 := by
    intro v hv
    obtain ⟨hvJ, hvc⟩ := (rem_edgeFam_iff hJ).mp hv
    rw [hdeg_edgeFam hvJ]
    exact hdeg6 v (mem_removable.mpr ⟨hvJ, hvc⟩)
  have h3 : ∀ v a b, Rem (edgeFam G J) 5 v → hdeg (edgeFam G J) v = 6 →
      Rem (edgeFam G J) 5 a → hdeg (edgeFam G J) a = 6 →
      Rem (edgeFam G J) 5 b → hdeg (edgeFam G J) b = 6 →
      OAdj (edgeFam G J) v a → OAdj (edgeFam G J) v b → a = b := by
    intro v a b hv hv6 ha ha6 hb hb6 hva hvb
    have hvH := hhigh v hv hv6
    have haH : a ∈ anchors G (highs G J) v :=
      mem_anchors.mpr ⟨hhigh a ha ha6, (oadj_edgeFam_iff.mp hva).2.2⟩
    have hbH : b ∈ anchors G (highs G J) v :=
      mem_anchors.mpr ⟨hhigh b hb hb6, (oadj_edgeFam_iff.mp hvb).2.2⟩
    exact card_le_one.mp (hmatch v hvH) a haH b hbH
  obtain ⟨Q, hQ6, hQ⟩ := h (edgeFam G J) (wf_edgeFam J)
    (fun hc => hJ (colOn_of_hcol_edgeFam hc)) h1 h2 h3
  obtain ⟨hQJ, hQc⟩ := isNClique_of_oclique_edgeFam hQ6 hQ
  exact ⟨Q, hQJ, hQc⟩

end BK9.K6Free

/-!
# The K₆-free theorem for finite graphs

`colorable_of_cliqueFree_six`: a finite graph with maximum degree at most nine and no `K₆` is
8-colourable.  `colorable_of_cliqueFree_six_finite` is the same statement with no decidability assumptions
(degree as the number of neighbours).
-/

namespace BK9.K6Free

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Theorem.**  If every vertex of the finite graph `G` has degree at most nine and `G`
has no clique on six vertices, then `G` is 8-colourable. -/
theorem colorable_of_cliqueFree_six (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 6) :
    G.Colorable 8 :=
  k6free_colorable_of_matching (matchingTheorem_of_hyper BK9.Hyper.hyperMatching) hΔ hK

/-- The same theorem with no decidability assumptions: a graph on a finite vertex set in which
every vertex has at most nine neighbours and there is no clique on six vertices is
8-colourable. -/
theorem colorable_of_cliqueFree_six_finite {V : Type*} [Finite V] (G : SimpleGraph V)
    (hΔ : ∀ v, (G.neighborSet v).ncard ≤ 9) (hK : G.CliqueFree 6) : G.Colorable 8 := by
  classical
  have := Fintype.ofFinite V
  refine colorable_of_cliqueFree_six (G := G) (fun v => ?_) hK
  have h := hΔ v
  rwa [Set.ncard_eq_toFinset_card', Set.toFinset_card,
    SimpleGraph.card_neighborSet_eq_degree] at h

end BK9.K6Free
