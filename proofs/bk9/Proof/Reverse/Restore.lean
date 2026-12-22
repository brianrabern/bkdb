import Reverse.Sparsity

/-! A-089 §4. All deleted nodes can be coloured, even after adding
one inequality with one endpoint on a deleted node. -/
open Finset
namespace BK9.Reverse
open K6Free

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S T D Q : Finset V} {X Y : Finset (Finset V)} {x y : V}

def cross (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :=
  (S ×ˢ T).filter fun p => G.Adj p.1 p.2

omit [DecidableEq V] in
@[simp] theorem cross_mem {e : V × V} :
    e ∈ cross G S T ↔ e.1 ∈ S ∧ e.2 ∈ T ∧ G.Adj e.1 e.2 := by
  simp [cross,and_assoc]

omit [DecidableEq V] in
theorem cross_size : (cross G S T).card = links G S T := by
  simp only [cross, links, card_filter, sum_product, degIn, anchors]

/-- The relative shift argument of BK9.CutIdentity, with no criticality assumption. -/
theorem color_join {k : ℕ} (hS : ColOn G S k) (hT : ColOn G T k)
    (h : links G S T < k) : ColOn G (S ∪ T) k := by
  obtain ⟨c,hc,hc'⟩ := hS
  obtain ⟨d,hd,hd'⟩ := hT
  let bad : V × V → ℕ := fun e => (c e.1 + (k - d e.2)) % k
  obtain ⟨t,ht,hb⟩ := exists_mem_notMem_of_card_lt_card
    (s := (cross G S T).image bad) (t := range k)
    (by rw [card_range]; exact card_image_le.trans_lt (by rwa [cross_size]))
  have ht' := mem_range.mp ht
  have safe : ∀ u ∈ S, ∀ v ∈ T, G.Adj u v → c u ≠ (d v + t) % k := by
    intro u hu v hv ha he
    refine hb (mem_image.mpr ⟨(u,v),cross_mem.mpr ⟨hu,hv,ha⟩,?_⟩)
    have hdv := hd v hv
    change (c u + (k - d v)) % k = t
    rw [he, Nat.mod_add_mod, show d v + t + (k - d v) = t + k by omega,
        Nat.add_mod_right,Nat.mod_eq_of_lt ht']
  refine ⟨fun v => if v ∈ S then c v else (d v + t) % k, ?_, ?_⟩
  · intro v hv
    dsimp only
    split
    · exact hc _ (by assumption)
    · exact Nat.mod_lt _ (by omega)
  · intro u hu v hv ha
    by_cases a : u ∈ S <;> by_cases b : v ∈ S <;> simp only [a,b,ite_true,ite_false]
    · exact hc' u a v b ha
    · exact safe _ a _ ((mem_union.mp hv).resolve_left b) ha
    · exact (safe _ b _ ((mem_union.mp hu).resolve_left a) ha.symm).symm
    · intro he
      have au := (mem_union.mp hu).resolve_left a
      have bv := (mem_union.mp hv).resolve_left b
      exact hd' u au v bv ha (Nat.ModEq.eq_of_lt_of_lt
        (Nat.ModEq.add_right_cancel' t (show d u + t ≡ d v + t [MOD k] from he))
        (hd u au) (hd v bv))

theorem link_extra (h : Disjoint S T) (x y : V) :
    links (G ⊔ SimpleGraph.edge x y) S T ≤ links G S T + 1 := by
  rw [← cross_size, ← cross_size]
  let w := if x ∈ S then (x,y) else (y,x)
  refine (card_le_card (t := insert w (cross G S T)) ?_).trans (card_insert_le ..)
  rintro ⟨u,v⟩ he
  obtain ⟨a,b,c⟩ := cross_mem.mp he
  rw [SimpleGraph.sup_adj,SimpleGraph.edge_adj] at c
  rcases c with e | ⟨(⟨rfl,rfl⟩|⟨rfl,rfl⟩),_⟩
  · exact mem_insert_of_mem (cross_mem.mpr ⟨a,b,e⟩)
  · exact mem_insert.mpr (Or.inl (by simp [w,a]))
  · have hn : v ∉ S := fun hv => disjoint_left.mp h hv b
    exact mem_insert.mpr (Or.inl (by simp [w,hn]))

theorem Marks.fill (m : Marks G D X) (x y : V)
    (hc : ColOn (G ⊔ SimpleGraph.edge x y) (keep D X) 5) (s : Y ⊆ X) :
    ColOn (G ⊔ SimpleGraph.edge x y) (cut Y ∪ keep D X) 5 := by
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    rcases Y.eq_empty_or_nonempty with rfl|hne
    · simpa [cut] using hc
    obtain ⟨Q,hq,hb⟩ := m.peel s hne
    have eq : cut Y ∪ keep D X = Q ∪ (cut (Y.erase Q) ∪ keep D X) := by
      have e : cut Y = Q ∪ cut (Y.erase Q) := by
        conv => lhs; rw [← insert_erase hq]
        simp only [cut,biUnion_insert,id]
      rw [e,union_assoc]
    have dis : Disjoint Q (cut (Y.erase Q) ∪ keep D X) := by
      apply disjoint_left.mpr
      intro w hw hr
      rcases mem_union.mp hr with a|b
      · obtain ⟨R,hR,h⟩ := mem_cut.mp a
        exact (mem_erase.mp hR).1 (m.nodes.uniqueAt h (s (mem_erase.mp hR).2) (s hq) hw)
      · exact (mem_sdiff.mp b).2 (mem_cut.mpr ⟨Q,s hq,hw⟩)
    rw [eq]
    apply color_join (colOn_of_card_le (m.nodes _ (s hq)).2.1.card_eq.le)
      (ih _ (erase_ssubset hq) ((erase_subset ..).trans s))
    have es : (cut Y ∪ keep D X) \ Q = cut (Y.erase Q) ∪ keep D X := by
      rw [eq]; ext v
      have hh := fun (hv : v ∈ Q) => disjoint_left.mp dis hv
      rw [mem_sdiff,mem_union]
      tauto
    rw [es] at hb
    exact (link_extra dis x y).trans_lt (by omega)

theorem Marks.inequality (m : Marks G D X) (hc : ColOn G (keep D X) 5)
    (hx : x ∈ cut X) (hy : y ∈ D) (hne : x ≠ y) :
    ∃ c : V → ℕ, (∀ a ∈ D, c a < 5) ∧
      (∀ a ∈ D, ∀ b ∈ D, G.Adj a b → c a ≠ c b) ∧ c x ≠ c y := by
  obtain ⟨c,hc,hc'⟩ := hc
  have hf : ColOn (G ⊔ SimpleGraph.edge x y) (keep D X) 5 := by
    refine ⟨c,hc,fun a ha b hb he => ?_⟩
    rw [SimpleGraph.sup_adj,SimpleGraph.edge_adj] at he
    rcases he with h|⟨(⟨rfl,rfl⟩|⟨rfl,rfl⟩),_⟩
    · exact hc' _ ha _ hb h
    · exact ((mem_sdiff.mp ha).2 hx).elim
    · exact ((mem_sdiff.mp hb).2 hx).elim
  have h := m.fill x y hf Subset.rfl
  unfold keep at h
  rw [union_sdiff_of_subset m.nodes.sub] at h
  obtain ⟨f,a,b⟩ := h
  refine ⟨f,a,fun u hu v hv he => b u hu v hv (Or.inl he),b x (m.nodes.sub hx) y hy ?_⟩
  exact Or.inr ((SimpleGraph.edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,hne⟩)
end BK9.Reverse
