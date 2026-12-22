import Partition.StageLinked

/-! VIII §2. Detect a cyclic edge by cuts. A predicate that is constant
along every other edge cannot separate its endpoints. -/

namespace BK9.V3.Histories
open Finset GallaiForest BK9.V3.Partition

variable {V : Type} [DecidableEq V] {G M : SimpleGraph V}
  {S T W A B : Finset V} {a b u v x : V} {P : V → Prop}

def OneCut (G : SimpleGraph V) (S : Finset V) (a b : V) (P : V → Prop) : Prop :=
  ∀ ⦃u v⦄, u ∈ S → v ∈ S → G.Adj u v → ¬ (u = a ∧ v = b ∨ u = b ∧ v = a) → (P u ↔ P v)

namespace OneCut
variable (c : OneCut G S a b P)
include c
omit [DecidableEq V] in
theorem mono (sub : T ⊆ S) : OneCut G T a b P :=
  fun _ _ hu hv => c (sub hu) (sub hv)

omit [DecidableEq V] in
theorem away (hu : u ∈ S) (hv : v ∈ S) (e : G.Adj u v) (ua : u ≠ a) (ub : u ≠ b) :
    P u ↔ P v := c hu hv e (by grind)

theorem linked (hu : u ∈ S.erase a) (h : Reach G (S.erase a) u v) : P u ↔ P v := by
  induction h with
  | refl => exact Iff.rfl
  | tail path edge ih =>
    obtain ⟨na,mem⟩ := mem_erase.mp (Reach.mem path hu)
    obtain ⟨na',mem'⟩ := mem_erase.mp edge.2
    exact ih.trans (c mem mem' edge.1 (by grind))

variable [DecidableRel M.Adj]

omit [DecidableEq V] in
theorem few (le : M ≤ G) (sub : A ⊆ S) (sub' : B ⊆ S) (dis : Disjoint A B)
    (left : ∀ u ∈ A, P u) (right : ∀ u ∈ B, ¬ P u) : crossing M A B ≤ 1 := by
  rw [← card_cutEdges]
  have pair {u v} (e : (u,v) ∈ cutEdges M A B) :
      u ∈ A ∧ v ∈ B ∧ (u = a ∧ v = b ∨ u = b ∧ v = a) := by
    obtain ⟨hu,hv,adj⟩ := mem_cutEdges.mp e
    exact ⟨hu,hv,by_contra fun no => right v hv
      ((c (sub hu) (sub' hv) (le adj) no).mp (left _ hu))⟩
  apply card_le_one.mpr
  rintro ⟨u,v⟩ h ⟨w,z⟩ h'
  obtain ⟨hu,hv,one⟩ := pair h
  obtain ⟨hw,hz,two⟩ := pair h'
  have uz : u ≠ z := ne_of_mem_of_not_mem hu (disjoint_right.mp dis hz)
  have wv : w ≠ v := ne_of_mem_of_not_mem hw (disjoint_right.mp dis hv)
  grind

theorem constant (le : M ≤ G) (sub : W ⊆ S)
    (cuts : ∀ A B, W = A ∪ B → Disjoint A B → A.Nonempty → B.Nonempty → 2 ≤ crossing M A B)
    (hu : u ∈ W) (hv : v ∈ W) : P u ↔ P v := by
  classical
  let A := W.filter P
  let B := W.filter (fun z => ¬ P z)
  have eq : W = A ∪ B := (filter_union_filter_not_eq _ _).symm
  have dis : Disjoint A B := disjoint_left.mpr fun _ ha hb =>
    (mem_filter.mp hb).2 (mem_filter.mp ha).2
  have upper := c.few le ((filter_subset P W).trans sub)
    ((filter_subset (fun z => ¬ P z) W).trans sub) dis
    (fun _ h => (mem_filter.mp h).2) (fun _ h => (mem_filter.mp h).2)
  have f (i j : V) (hi : i ∈ W) (hj : j ∈ W) (pi : P i) : P j := by
    by_contra no
    exact Nat.not_succ_le_self 1 ((cuts A B eq dis ⟨i,mem_filter.mpr ⟨hi,pi⟩⟩
      ⟨j,mem_filter.mpr ⟨hj,no⟩⟩).trans upper)
  exact ⟨f _ _ hu hv,f _ _ hv hu⟩
end OneCut

variable [DecidableRel G.Adj]

theorem cyclic_cut (h : Cyclic G S a b) (c : OneCut G S a b P) : P a ↔ P b := by
  obtain ⟨ha,hb,v,hv,ne,path⟩ := h
  obtain ⟨mem,e⟩ := mem_anchors.mp hb
  obtain ⟨mem',e'⟩ := mem_anchors.mp hv
  exact (c.away mem' ha e'.symm e'.ne.symm ne).symm.trans
    (c.linked (mem_erase.mpr ⟨e.ne.symm,mem⟩) path).symm

theorem cyclic_of_cut (ha : a ∈ S) (hb : b ∈ S) (e : G.Adj a b)
    (test : ∀ P, OneCut G S a b P → (P a ↔ P b)) : Cyclic G S a b := by
  refine ⟨ha,mem_anchors.mpr ⟨hb,e⟩,?_⟩
  by_contra no
  let P := Reach G (S.erase a) b
  have out : ¬ P a := fun h => notMem_erase _ _ (Reach.mem h (mem_erase.mpr ⟨e.ne.symm,hb⟩))
  have step {u v : V} (hv : v ∈ S) (adj : G.Adj u v)
      (ne : ¬ (u = b ∧ v = a)) (h : P u) : P v := by
    by_cases va : v = a
    · subst v
      exact (no ⟨u,mem_anchors.mpr ⟨(mem_erase.mp (Reach.mem h
        (mem_erase.mpr ⟨e.ne.symm,hb⟩))).2,adj.symm⟩,fun he => ne ⟨he,rfl⟩,h⟩).elim
    exact h.tail ⟨adj,mem_erase.mpr ⟨va,hv⟩⟩
  apply out
  apply (test P ?_).mpr (.refl)
  intro u v hu hv adj ne
  exact ⟨step hv adj (fun h => ne (.inr h)),step hu adj.symm (fun h => ne (.inl h.symm))⟩

theorem cyclic_symm (h : Cyclic G S a b) : Cyclic G S b a := by
  obtain ⟨hb,e⟩ := mem_anchors.mp h.2.1
  apply cyclic_of_cut hb h.1 e.symm
  intro P c
  exact (cyclic_cut h (P := P) (fun _ _ hu hv adj no => c hu hv adj
    (fun h => no h.symm))).symm

theorem cyclic_mono (h : Cyclic G S a b) (sub : S ⊆ T) : Cyclic G T a b := by
  obtain ⟨hb,e⟩ := mem_anchors.mp h.2.1
  exact cyclic_of_cut (sub h.1) (sub hb) e fun _ c => cyclic_cut h (c.mono sub)

noncomputable def cyclicRows (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (u : V) :
    Finset V := by
  classical
  exact S.filter (Cyclic G S u)

@[simp] theorem mem_cyclicRows : v ∈ cyclicRows G S u ↔ Cyclic G S u v := by
  classical
  exact mem_filter.trans (and_iff_right_of_imp fun h => (mem_anchors.mp h.2.1).1)

theorem cyclic_sub : cyclicRows G S u ⊆ anchors G S u :=
  fun _ h => (mem_cyclicRows.mp h).2.1

end BK9.V3.Histories
