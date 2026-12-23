import VacancyBounds

/-! # A shared vacancy forces the fourth departure in a six -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {s t : Sides V} {b : Bool} {x y z : V}
    {D A U F : Finset V} {K : Key V}

/-- If the second five meets the six only at y, then y already
has nine neighbours. A vertex that would prevent a departure must
lie in the second five, contrary to the second-five lemma. -/
theorem single_contact (m : Reverse.Minimum G) (six : G.IsNClique 6 U)
    (a : G.IsNClique 5 A) (inter : A ∩ U = {y}) (f : G.IsNClique 5 F)
    (sub : F ⊆ U) (yf : y ∈ F) (zf : z ∈ F) (ne : z ≠ y) : Permitted G F z := by
  have ya : y ∈ A := (mem_inter.mp (show y ∈ A ∩ U by simp [inter])).1
  intro v out hit
  by_contra miss
  have off : v ∉ U := fun h => miss (six.isClique h (sub zf) (fun e => out (e.symm ▸ zf)))
  have yv := hit y (mem_erase.mpr ⟨ne.symm,yf⟩)
  have va : v ∈ A := by
    by_contra no
    have bound := le_degIn_of_subset (G := G) (v := y)
      (erase_subset y (insert v (A ∪ U))) (by
        intro u hu
        obtain ⟨uy,h⟩ := mem_erase.mp hu
        rcases mem_insert.mp h with rfl | h
        · exact yv.symm
        rcases mem_union.mp h with i | i
        · exact a.isClique ya i uy.symm
        exact six.isClique (sub yf) i uy.symm)
    have cap := bound.trans ((degIn_le_degree _ _).trans (m.degree_le y))
    rw [card_erase_of_mem (mem_insert_of_mem (mem_union_left U ya)),
      card_insert_of_notMem (fun h => (mem_union.mp h).elim no off)] at cap
    have eq := card_union_add_card_inter A U
    rw [inter,card_singleton,a.card_eq,six.card_eq] at eq
    omega
  have dis : Disjoint ((A.erase y).erase v) (F.erase z ∪ {v,z}) := by
    apply Finset.disjoint_left.mpr
    intro u hu h
    obtain ⟨uv,j⟩ := mem_erase.mp hu
    obtain ⟨uy,ua⟩ := mem_erase.mp j
    have uu : u ∈ U := by
      rcases mem_union.mp h with i | i
      · exact sub (mem_of_mem_erase i)
      exact (mem_singleton.mp ((mem_insert.mp i).resolve_left uv)).symm ▸ sub zf
    exact uy (mem_singleton.mp (inter ▸ mem_inter.mpr ⟨ua,uu⟩))
  apply Tips.no_second_five m (f.erase_of_mem zf) (fun e : v = z => out (e.symm ▸ zf)) miss hit
    (fun _ h => f.isClique zf (mem_erase.mp h).2 (mem_erase.mp h).1.symm)
    (mem_erase.mpr ⟨ne.symm,yf⟩) dis
  rw [insert_erase (mem_erase.mpr ⟨yv.ne,va⟩),insert_erase ya]
  exact a

theorem six_permission (m : Reverse.Minimum G) (six : G.IsNClique 6 U)
    (a : G.IsNClique 5 A) (ya : y ∈ A) (yu : y ∈ U)
    (hi : (A ∩ U).card ≤ 3) (small : ¬ Large G y)
    (f : G.IsNClique 5 F) (sub : F ⊆ U) (zf : z ∈ F) (ne : z ≠ y) :
    Permitted G F z := by
  by_cases low : 2 ≤ (A ∩ U).card
  · have no : ¬ Tips.HasSeven G (A ∪ U) := by
      rintro ⟨L,h,q⟩
      obtain ⟨v,vl,off⟩ := exists_mem_notMem_of_card_lt_card
        (show U.card < L.card by rw [six.card_eq,q.card_eq]; decide)
      exact small (Large.five ⟨L,q,vl⟩ m a ((mem_union.mp (h vl)).resolve_right off) ya)
    intro v out hit
    by_cases h : v ∈ U
    · exact six.isClique h (sub zf) (fun e => out (e.symm ▸ zf))
    have cap := wing_three m a six low hi no h
    have le := card_le_card (show F.erase z ⊆ anchors G U v from
      fun _ hv => mem_anchors.mpr ⟨sub (mem_of_mem_erase hv),hit _ hv⟩)
    rw [(f.erase_of_mem zf).card_eq] at le
    exact (by change (anchors G U v).card ≤ 3 at cap; omega : False).elim
  have inter : A ∩ U = {y} := (eq_of_subset_of_card_le
    (singleton_subset_iff.mpr (mem_inter.mpr ⟨ya,yu⟩)) (by rw [card_singleton]; omega)).symm
  obtain ⟨L,inc,l,sz⟩ := exists_subsuperset_card_eq (show ({y,z} : Finset V) ⊆ U from
    insert_subset yu (singleton_subset_iff.mpr (sub zf))) (show ({y,z} : Finset V).card ≤ 5 by
      rw [card_pair ne.symm]; decide) (by rw [six.card_eq]; decide)
  have q : G.IsNClique 5 L := ⟨fun _ i _ j e => six.isClique (l i) (l j) e,sz⟩
  have ok := single_contact m six a inter q l (inc (by simp)) (inc (by simp)) ne
  exact ok.transfer m six.isClique l sub f zf

/-- Two disjoint sides give fives meeting only at the vacancy.
In particular its universal clique has size at most six. -/
theorem shared_bound (m : Reverse.Minimum G) (p : P.Peak G s)
    (w : P.Walk G s x t y) (k : D ∈ P.key G s b y) (other : P.key G s (!b) y ≠ ∅) :
    (core G D).card ≤ 6 ∧ ((core G D).card = 6 →
      ∀ F ⊆ core G D, G.IsNClique 5 F → ∀ z ∈ F, z ≠ y → Permitted G F z) := by
  obtain ⟨E,ke⟩ := ne_empty_iff_nonempty.mp other
  obtain ⟨_,_,q⟩ := w.face rfl k
  obtain ⟨_,_,a⟩ := w.face rfl ke
  let A := insert y (E ∩ t (!b))
  have ya : y ∈ A := mem_insert_self _ _
  have one : (insert y (D ∩ t b) ∩ A).card ≤ 1 := by
    apply (card_le_card (t := {y}) ?_).trans (card_singleton _).le
    intro v hv
    obtain ⟨i,j⟩ := mem_inter.mp hv
    apply mem_singleton.mpr
    by_contra ne
    exact disjoint_left.mp (w.gap.prim b).disj
      (mem_inter.mp ((mem_insert.mp i).resolve_left ne)).2
      (mem_inter.mp ((mem_insert.mp j).resolve_left ne)).2
  have small : ¬ Large G y := fun big =>
    (by have := big.inter m q a (mem_insert_self ..) ya; unfold A at one; omega : False)
  have yu := universal m p (mem_holesAt.mpr ⟨_,w⟩) k
  constructor
  · by_contra! big
    obtain ⟨L,inc,l,sz⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr yu)
      (show ({y} : Finset V).card ≤ 7 by simp) big
    exact small ⟨L,⟨fun _ i _ j e => core_clique (l i) (l j) e,sz⟩,inc (mem_singleton_self _)⟩
  intro sz F sub f z zf ne
  have d := transfer_record (w.start_gap.prim _).left w.eq.symm (mem_key.mp k).1
  have hi : (A ∩ core G D).card ≤ 3 := by
    have inc : A ∩ core G D ⊆ core G D \ (core G D ∩ t b) := by
      intro v hv
      obtain ⟨i,j⟩ := mem_inter.mp hv
      refine mem_sdiff.mpr ⟨j,fun h => ?_⟩
      rcases mem_insert.mp i with rfl | l
      · exact w.gap.out _ (mem_inter.mp h).2
      exact disjoint_left.mp (w.gap.prim b).disj (mem_inter.mp h).2 (mem_inter.mp l).2
    have le := card_le_card inc
    rw [card_sdiff_of_subset inter_subset_left,sz,seats d (w.gap.prim b).left] at le
    omega
  exact six_permission m ⟨core_clique,sz⟩ a ya yu hi small f sub zf ne

#print axioms shared_bound
end ThreeEdges.Support.Policy
