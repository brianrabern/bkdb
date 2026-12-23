import Partition.TipBudget

/-! # A353 v2 V §3. Counted components on the side losing the two tips -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj]
  {H W C S : Finset V} {a b p x : V} {U : Finset (Finset V)}

/-- A newly counted component missing the witness remainder cannot
contain the returning row p, which is adjacent to x. Its failure of closure
on the old side must therefore be an external tip contact. -/
theorem far_tip_edge (hx : x ∈ W \ {a,b}) (sub : W ⊆ H) (px : G.Adj p x)
    (new : C ∈ counted G (insert p (H \ {a,b})) \ counted G H)
    (far : Disjoint C (W \ {a,b})) : ∃ e ∈ links G (H \ W) {a,b}, e.2 ∈ C := by
  obtain ⟨count,old⟩ := mem_sdiff.mp new
  obtain ⟨cs,tree,closed⟩ := mem_counted.mp count
  have pc : p ∉ C := fun hit => disjoint_left.mp far
    (closed _ hit _ (mem_insert_of_mem (sdiff_subset_sdiff sub (Subset.refl _) hx)) px) hx
  have inc : C ⊆ H \ {a,b} := fun _ hv =>
    (mem_insert.mp (cs hv)).resolve_left (fun e => pc (e ▸ hv))
  by_contra no
  apply old
  refine mem_counted.mpr ⟨inc.trans sdiff_subset,tree,?_⟩
  intro u uc v vh adj
  by_cases tip : v ∈ ({a,b} : Finset V)
  · have uw : u ∉ W := fun uw =>
      disjoint_left.mp far uc (mem_sdiff.mpr ⟨uw,(mem_sdiff.mp (inc uc)).2⟩)
    have out := mem_sdiff.mpr (show u ∈ H ∧ u ∉ W from ⟨(mem_sdiff.mp (inc uc)).1,uw⟩)
    exact (no ⟨(v,u),mem_links.mpr ⟨⟨tip,out⟩,adj.symm⟩,uc⟩).elim
  exact closed _ uc _ (mem_insert_of_mem (mem_sdiff.mpr ⟨vh,tip⟩)) adj

variable [Fintype V]

theorem Witness.tip_count (w : Witness G H J W) (free : Free G H)
    (ha : a ∈ W) (hb : b ∈ W) (diff : a ≠ b) (miss : ¬ G.Adj a b)
    (ca : degIn J W a ≤ 5) (cb : degIn J W b ≤ 5)
    (hx : x ∈ W \ {a,b}) (px : G.Adj p x) :
    (counted G (insert p (H \ {a,b}))).card + 8 ≤ (counted G H).card +
      degIn J W a + degIn J W b + degIn G (H \ W) a + degIn G (H \ W) b := by
  classical
  let S := insert p (H \ {a,b})
  let U := counted G S \ counted G H
  let near := fun C : Finset V => ¬ Disjoint C (W \ {a,b})
  have sub : W \ {a,b} ⊆ S := (sdiff_subset_sdiff w.sub (Subset.refl _)).trans (subset_insert _ _)
  have inc : U ⊆ counted G S := sdiff_subset
  have close := w.tip_budget free ha hb diff miss ca cb sub
    (show U.filter near ⊆ counted G S from (filter_subset _ _).trans inc)
    (fun _ h => (mem_filter.mp h).2)
  have outside : U.filter (fun C => ¬ near C) ⊆ touched G S (links G (H \ W) {a,b}) := by
    intro C hc
    obtain ⟨mem,off⟩ := mem_filter.mp hc
    exact mem_touched.mpr ⟨inc mem,far_tip_edge hx w.sub px mem (not_not.mp off)⟩
  have far := (card_le_card outside).trans (touched_le G S _)
  rw [links_card,sum_insert (by simpa using diff),sum_singleton] at far
  have parts := card_filter_add_card_filter_not (s := U) near
  have le : (counted G S).card ≤ (counted G H).card + U.card := by
    have eq := card_sdiff_add_card_inter (counted G S) (counted G H)
    have bound := card_le_card (inter_subset_right (s₁ := counted G S) (s₂ := counted G H))
    unfold U
    omega
  change (counted G S).card + 8 ≤ _
  omega

omit [Fintype V] in
theorem edges_erase (ha : a ∈ H) : edges G H = edges G (H.erase a) + degIn G H a := by
  have key := edges_insert (G := G) (notMem_erase a H)
  rw [insert_erase ha,degIn,anchors,filter_erase,
    erase_eq_of_notMem (fun h : a ∈ H.filter (G.Adj a) => (mem_filter.mp h).2.ne rfl)] at key
  exact key

omit [Fintype V] in
theorem independent_edges (ha : a ∈ H) (hb : b ∈ H) (diff : a ≠ b) (miss : ¬ G.Adj a b) :
    edges G H = edges G (H \ {a,b}) + degIn G H a + degIn G H b := by
  have key := edges_erase (G := G) (mem_erase.mpr (show a ≠ b ∧ a ∈ H from ⟨diff,ha⟩))
  have same : degIn G (H.erase b) a = degIn G H a := by
    rw [degIn,anchors,filter_erase,erase_eq_of_notMem (fun h => miss (mem_filter.mp h).2)]
    rfl
  rw [sdiff_insert,sdiff_singleton_eq_erase,edges_erase hb,key,same]

/-- The first side saves at least four cost units even if both tips are high. -/
theorem Witness.tip_saving (w : Witness G H J W) (free : Free G H)
    (ha : a ∈ W) (hb : b ∈ W) (diff : a ≠ b) (miss : ¬ G.Adj a b)
    (ca : degIn J W a ≤ 5) (cb : degIn J W b ≤ 5)
    (hx : x ∈ W \ {a,b}) (px : G.Adj p x)
    (out : p ∉ H) (returning : degIn G (H \ {a,b}) p ≤ 4) :
    cost G (insert p (H \ {a,b})) + 4 ≤ cost G H := by
  have num := w.tip_count free ha hb diff miss ca cb hx px
  have left : degIn J W a ≤ degIn G W a := card_le_card (w.anchors_le a)
  have right : degIn J W b ≤ degIn G W b := card_le_card (w.anchors_le b)
  have split (u : V) : degIn G H u = degIn G (H \ W) u + degIn G W u := by
    rw [← degIn_union sdiff_disjoint,sdiff_union_of_subset w.sub]
  unfold cost
  rw [edges_insert (fun h => out (mem_sdiff.mp h).1),
    independent_edges (w.sub ha) (w.sub hb) diff miss,split,split b]
  omega

end BK9.V3.Partition
