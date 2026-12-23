import SharedSix

/-! # Counting the reachable vertices on both sides -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {s t r : Sides V} {b : Bool} {x y : V}
    {K : Key V}

/-- Every vertex is counted once on each side. A vacancy is outside
twice. If no class has an excess outside, every class balances exactly. -/
theorem tally (h : Gap G s x) (U : Finset V) (key : Bool → V → Key V)
    (le : ∀ b K, let A := U.filter fun v => key b v = K
                 (A \ s b).card ≤ (A ∩ s b).card) :
    x ∉ U ∧ ∀ b K, let A := U.filter fun v => key b v = K
                   (A \ s b).card = (A ∩ s b).card := by
  have count (b) (T : Finset V) :
      ∑ K, (T.filter fun v => key b v = K).card = T.card := by
    simpa using sum_card_fiberwise_eq_card_filter T univ (key b)
  let F (b : Bool) (K : Key V) := U.filter fun v => key b v = K
  have left (b) : ∑ K, (F b K \ s b).card = (U \ s b).card := by
    rw [← count b (U \ s b)]
    apply sum_congr rfl
    intro i _
    congr 1
    ext
    simp [F,and_right_comm]
  have right (b) : ∑ K, (F b K ∩ s b).card = (U ∩ s b).card := by
    rw [← count b (U ∩ s b)]
    apply sum_congr rfl
    intro i _
    congr 1
    ext
    simp [F,and_right_comm]
  have bound (b) : (U \ s b).card ≤ (U ∩ s b).card := by
    rw [← left,← right]
    exact sum_le_sum fun K _ => le b K
  have sub (b) : U ∩ s (!b) ⊆ U \ s b :=
    fun _ hv => mem_sdiff.mpr ⟨(mem_inter.mp hv).1,
      Finset.disjoint_right.mp (h.prim b).disj (mem_inter.mp hv).2⟩
  have eq (b) : (U \ s b).card = (U ∩ s b).card := by
    have a := card_le_card (sub b)
    have c := card_le_card (sub (!b))
    rw [Bool.not_not] at c
    have := bound (!b)
    exact le_antisymm (bound b) (c.trans (this.trans a))
  constructor
  · intro hx
    have e := eq_of_subset_of_card_le (sub false) (by
      rw [eq false]
      exact (card_le_card (sub true)).trans (bound true))
    have hit : x ∈ U \ s false := mem_sdiff.mpr ⟨hx,h.out _⟩
    rw [← e] at hit
    exact h.out _ (mem_inter.mp hit).2
  intro b i
  have same : ∑ K, (F b K \ s b).card = ∑ K, (F b K ∩ s b).card := by
    rw [left,right,eq]
  exact (sum_eq_sum_iff_of_le (fun j _ => le b j)).mp same i (mem_univ _)

def Shared (P : Policy V) (G : SimpleGraph V) (s : Sides V) (v : V) :=
  ∀ b, P.key G s b v ≠ ∅

theorem closed_le (m : Reverse.Minimum G) (p : P.Peak G s) (h : Gap G s x)
    (all : ∀ v ∈ P.group G s x b K, P.Shared G s v) :
    (P.group G s x b K \ s b).card ≤ (P.group G s x b K ∩ s b).card := by
  let A := P.group G s x b K
  rcases A.eq_empty_or_nonempty with empty | ⟨v,hv⟩
  · change (A \ s b).card ≤ (A ∩ s b).card
    simp [empty]
  obtain ⟨live,k⟩ := mem_filter.mp hv
  obtain ⟨D,hit⟩ := ne_empty_iff_nonempty.mp (all v hv b)
  obtain ⟨_,w⟩ := mem_holesAt.mp live
  have cap := (shared_bound m p w hit (all v hv (!b))).1
  have seats' := seats (mem_key.mp hit).1 (h.prim b).left
  have sub : A \ s b ⊆ core G D \ s b :=
    sdiff_subset_sdiff (group_sub m p (k ▸ hit)) Subset.rfl
  have le := card_le_card sub
  have := card_sdiff_add_card_inter (core G D) (s b)
  by_cases few : (A ∩ s b).card < 3
  · exact closed_count m p (k ▸ hit) hv few
  change (A \ s b).card ≤ (A ∩ s b).card
  omega

theorem opening (m : Reverse.Minimum G) (p : P.Peak G s) (h : Gap G s x) :
    ∃ t y b, P.Walk G s x t y ∧ Free G (insert y (t b)) := by
  by_contra! no
  have all (v) (hv : v ∈ P.holesAt G s x) : P.Shared G s v := by
    obtain ⟨t,w⟩ := mem_holesAt.mp hv
    exact fun b e => no t v b w ((w.free p b).mpr e)
  have out := (tally h (P.holesAt G s x) (P.key G s)
    (fun _ _ => closed_le m p h fun v hv => all v (mem_filter.mp hv).1)).1
  exact out (mem_holesAt.mpr ⟨_,.start h⟩)

omit [DecidableRel G.Adj] in
theorem Ext.backed (e : P.Ext G s t) (a : P.Backed G s) : P.Backed G t := by
  intro b D no
  obtain ⟨E,k,le⟩ := a b D no
  obtain ⟨A,d,sub⟩ := mem_upper.mp (e.up (mem_upper.mpr
    (show ∃ A, P.has G s (!b) A ∧ A ⊆ E from ⟨E,k,Subset.rfl⟩) :
      (!b,E) ∈ P.upper G s))
  exact ⟨A,d,(card_le_card (union_subset_union (Subset.rfl : D ⊆ D) sub)).trans le⟩

omit [DecidableRel G.Adj] in
theorem Ext.of_sub (inc : ∀ b, s b ⊆ t b) : P.Ext G s t := by
  have keep {b D} (h : P.has G s b D) : P.has G t b D := by
    obtain ⟨mark,Q,f,rfl⟩ := h
    exact ⟨mark,Q,⟨f.sub.trans (inc b),f.four,f.extendsTo⟩,rfl⟩
  refine ⟨?_,fun _ _ _ h => keep h⟩
  intro p hp
  obtain ⟨D,h,d⟩ := mem_upper.mp hp
  exact mem_upper.mpr ⟨D,keep h,d⟩

theorem fill (m : Reverse.Minimum G) (h : Gap G t y) (ok : Free G (insert y (t b))) :
    ∃ u, Complete G u ∧ u b = insert y (t b) ∧ u (!b) = t (!b) ∧ ∀ i, t i ⊆ u i := by
  let u : Sides V := fun i => if i = b then insert y (t b) else t i
  have e : u b = insert y (t b) := ite_eq_left rfl
  have o : u (!b) = t (!b) := ite_eq_right (by cases b <;> decide)
  have p := h.prim b
  have a : Primary G (u b) (u (!b)) := by
    rw [e,o]
    exact p.fill (h.hole b) ok (p.feasible (m.degree_le y) (h.hole b) ok).2.1.le
  have f : Filled (u b) (u (!b)) := by
    rw [e,o]
    intro v
    by_cases ne : v = y
    · exact .inl (mem_insert.mpr (.inl ne))
    exact (h.filled b v ne).imp_left mem_insert_of_mem
  refine ⟨u,?_,e,o,?_⟩
  · intro i
    by_cases ib : i = b
    · subst i; exact ⟨a,f⟩
    rw [Bool.eq_not_of_ne ib,Bool.not_not]
    exact ⟨a.flip,fun v => (f v).symm⟩
  intro i
  by_cases ib : i = b
  · subst i; rw [e]; exact subset_insert _ _
  rw [Bool.eq_not_of_ne ib,o]

/-- A maximum among one-hole states extends to a full state.
Consequently permitting one vacancy cannot improve a full maximum. -/
theorem extend_gap (m : Reverse.Minimum G) (h : Gap G s x) (a : P.Backed G s) :
    ∃ u, Complete G u ∧ P.Ext G s u := by
  classical
  let C := univ.filter fun t => (∃ y, Gap G t y) ∧ P.Ext G s t
  obtain ⟨t,ht,best⟩ := exists_max_image C (fun t => (P.upper G t).card)
    ⟨s,mem_filter.mpr ⟨mem_univ _,⟨x,h⟩,Ext.refl⟩⟩
  obtain ⟨⟨y,g⟩,e⟩ := (mem_filter.mp ht).2
  have p : P.Peak G t := ⟨e.backed a,fun u z l d => (eq_of_subset_of_card_le d.up
    (best u (mem_filter.mpr ⟨mem_univ _,⟨z,l⟩,e.trans d⟩))).symm⟩
  obtain ⟨v,z,b,w,ok⟩ := opening m p g
  obtain ⟨u,c,_,_,sub⟩ := fill m w.gap ok
  have d : P.Ext G t v := ⟨w.eq.ge,fun _ _ _ k => transfer_record (g.prim _).left w.eq.symm k⟩
  exact ⟨u,c,e.trans (d.trans (Ext.of_sub sub))⟩

theorem Best.flat (br : P.Best G r) (m : Reverse.Minimum G) (a : P.Backed G r)
    (h : Gap G s x) (e : P.Ext G r s) : P.upper G s = P.upper G r ∧ P.Peak G s := by
  have top {t : Sides V} {z} (g : Gap G t z) (d : P.Ext G r t) : P.upper G t = P.upper G r := by
    obtain ⟨u,c,k⟩ := extend_gap m g (d.backed a)
    exact (eq_of_subset_of_card_le d.up
      ((card_le_card k.up).trans (br.2 _ c (d.trans k).keep))).symm
  exact ⟨top h e,e.backed a,fun _ _ l d => (top l (e.trans d)).trans (top h e).symm⟩

#print axioms extend_gap
end ThreeEdges.Support.Policy
