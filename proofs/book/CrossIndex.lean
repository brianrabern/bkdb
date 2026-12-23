import CrossSwap

/-! # A single bit distinguishes the two possible triples in a six -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}

open BK9.V3

/-- A vertex outside K seeing three vertices in K either sees
the entire displayed triple or misses it. -/
private theorem triples (m : Reverse.Minimum G) (t : Triangle G R D)
    (u : Triangle G Q D) (meet : ¬ Disjoint (R ∩ D) (Q ∩ D)) :
    R ∩ D = Q ∩ D := by
  obtain ⟨x,xr,xq⟩ := not_disjoint_iff.mp meet
  obtain ⟨far,row,_⟩ := Tips.triangle_wings m t.five t.six t.three t.small
  obtain ⟨z,zq,zd⟩ := exists_mem_notMem_of_card_lt_card
    (show (Q ∩ D).card < Q.card by rw [u.three,u.five.card_eq]; decide)
  have out : z ∉ D := fun h => zd (mem_inter.mpr ⟨zq,h⟩)
  have see (v) (hv : v ∈ Q ∩ D) : G.Adj z v :=
    u.five.isClique zq (mem_inter.mp hv).1 (fun e => zd (e.symm ▸ hv))
  have zr : z ∈ R := by
    by_contra no
    have off : z ∈ Tips.off R D := mem_sdiff.mpr ⟨mem_univ _,by simp [no,out]⟩
    have eq := (row x xr).2 z (mem_anchors.mpr ⟨off,(see x xq).symm⟩)
    have sub : Q ∩ D ⊆ anchors G (R ∪ D) z :=
      fun v hv => mem_anchors.mpr ⟨mem_union_right _ (mem_inter.mp hv).2,see v hv⟩
    have := card_le_card sub
    rw [eq,card_singleton,u.three] at this
    omega
  symm
  apply eq_of_subset_of_card_le _ (by rw [t.three,u.three])
  intro v hv
  have vd := (mem_inter.mp hv).2
  exact mem_inter.mpr ⟨by
    by_contra no
    exact far _ (mem_sdiff.mpr ⟨zr,out⟩) _ (mem_sdiff.mpr ⟨vd,no⟩) (see _ hv),vd⟩

noncomputable def center (G : SimpleGraph V) (D : Finset V) : Finset V := by
  classical
  exact if h : ∃ A, Triangle G A D then h.choose ∩ D else ∅

theorem same_half (m : Reverse.Minimum G) (t : Triangle G R D) (hx : x ∈ R ∩ D)
    (hw : w ∈ D) :
    (w ∈ center G D ↔ x ∈ center G D) ↔ w ∈ R := by
  classical
  have h : ∃ A, Triangle G A D := ⟨_,t⟩
  unfold center
  rw [dite_eq_left h]
  by_cases dis : Disjoint (R ∩ D) (h.choose ∩ D)
  · have eq : R ∩ D ∪ h.choose ∩ D = D := by
      apply eq_of_subset_of_card_le (union_subset inter_subset_right inter_subset_right)
      rw [card_union_of_disjoint dis,t.three,h.choose_spec.three,t.six.card_eq]
    have out := Finset.disjoint_left.mp dis hx
    have either := mem_union.mp (show w ∈ R ∩ D ∪ h.choose ∩ D from eq.symm ▸ hw)
    have far : w ∈ R ∩ D → w ∉ h.choose ∩ D := fun h => Finset.disjoint_left.mp dis h
    simp only [mem_inter] at *
    tauto
  rw [← triples m t h.choose_spec dis]
  simp [hx,hw]

noncomputable def representative {α : Type} (f : V → α) (v : V) : V :=
  Classical.choose (show ∃ u, f u = f v from ⟨v,rfl⟩)

omit [Fintype V] [DecidableEq V] in
theorem same_rep {α : Type} (f : V → α) :
    representative f x = representative f w ↔ f x = f w := by
  have val (v : V) : f (representative f v) = f v :=
    Classical.choose_spec (show ∃ u, f u = f v from ⟨v,rfl⟩)
  constructor
  · intro e
    exact (val x).symm.trans ((congrArg f e).trans (val w))
  have aux (a : α) (h : ∃ u, f u = a) (k : f w = a) :
      Classical.choose h = representative f w := by subst a; rfl
  exact fun e => aux _ _ e.symm

noncomputable def splitSix (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) : Division V := by
  classical
  exact ⟨fun v => match P.name G r v with
    | some i => decide (v ∈ center G i.2)
    | none => false,
    representative (fun v i => P.key G r i v)⟩

noncomputable abbrev tag (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) := P.index G r (P.splitSix G r)

theorem ordinary (nx : ¬ P.Player G r x) :
    P.tag G r w = P.tag G r x ↔
      ¬ P.Player G r w ∧ ∀ i, P.key G r i w = P.key G r i x := by
  classical
  by_cases p : P.Player G r w
  · obtain ⟨_,_,n,_⟩ := show P.Player G r w from p
    simp [tag,index,nx,p,n]
  simp only [tag,index,ite_eq_right nx,↓reduceIte,splitSix,Sum.inr.injEq,same_rep,
    p,not_false_eq_true,true_and]
  exact funext_iff

theorem on_six (m : Reverse.Minimum G) (t : Triangle G R D)
    (hx : x ∈ R ∩ D) (px : P.Player G r x) (nx : P.name G r x = some (b,D)) :
    P.tag G r w = P.tag G r x ↔
      P.Player G r w ∧ P.name G r w = some (b,D) ∧ w ∈ R := by
  classical
  have forward (p : P.Player G r w) (n : P.name G r w = some (b,D)) :
      P.tag G r w = P.tag G r x ↔ w ∈ R := by
    obtain ⟨i,E,k,_,F,sub,_,wf,_⟩ := show P.Player G r w from p
    rw [n] at k
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj k)
    simpa [tag,index,p,n,px,nx,t.six.card_eq,splitSix] using same_half m t hx (sub wf)
  constructor
  · intro e
    have code := (assigned (P.splitSix G r)).mpr ⟨px,nx⟩
    rw [← show P.index G r (P.splitSix G r) w = P.index G r (P.splitSix G r) x from e] at code
    obtain ⟨p,n⟩ := (assigned _).mp code
    exact ⟨p,n,(forward p n).mp e⟩
  exact fun ⟨p,n,h⟩ => (forward p n).mpr h

#print axioms on_six
end ThreeEdges.Support.Policy
