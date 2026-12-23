import NineBody

/-! # Three representatives per label force four on a triangle -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

variable {A B L U : Finset V} {F : SimpleGraph V} [DecidableRel F.Adj]

open Relation LowTriangle

variable {t h : Sides V}

theorem four_reps (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (i : P.Appears G r K b h J W T x y) :
    ∃ R : Kind V, ∃ L : Finset V, 4 ≤ L.card ∧ ∀ v ∈ L, P.OfKind G r K b h v R := by
  classical
  let f := P.OfKind G r K b h
  let rows (R : Kind V) := univ.filter fun x => f x R
  let types := univ.filter fun R => (rows R).Nonempty
  let here (R : Kind V) := rows R ∩ h b
  let A := types.biUnion here
  let B := types.biUnion rows
  have ht {v R} (p : f v R) : R ∈ types :=
    mem_filter.mpr ⟨mem_univ _,v,mem_filter.mpr ⟨mem_univ _,p⟩⟩
  have hv {R} (hr : R ∈ types) : 1 ≤ (here R).card := by
    obtain ⟨v,hv⟩ := (mem_filter.mp hr).2
    have p : f v R := (mem_filter.mp hv).2
    obtain ⟨s,path,J,dec,W,y,a,eq⟩ := p
    obtain ⟨u,uh,pu⟩ := first_kind m sel path (a.q.1.sub a.d.hx) (show f v R from ⟨s,path,J,dec,W,y,a,eq⟩)
    exact card_pos.mpr ⟨u,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,pu⟩,uh⟩⟩
  let start : Kind V := (T,rest W T x y)
  have hy : f y start := by
    simpa only [f,start,LowTriangle.rest,insert_comm y x] using i.swap.kind (h := h) .refl
  have dup : 1 < (here start).card := by
    exact one_lt_card.mpr ⟨x,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,i.kind .refl⟩,
      i.q.1.sub i.d.hx⟩,y,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hy⟩,
      i.q.1.sub i.d.hy⟩,i.d.ne⟩
  have less : types.card < A.card := by
    have dis : (↑types : Set (Kind V)).PairwiseDisjoint here := by
      intro R _ L _ ne
      exact Finset.disjoint_left.mpr fun v vr vl => ne (OfKind.unique m sel
        (show f v R from (mem_filter.mp (mem_inter.mp vr).1).2)
        (show f v L from (mem_filter.mp (mem_inter.mp vl).1).2))
    unfold A
    rw [card_biUnion dis]
    simpa using (sum_lt_sum (s := types) (f := fun _ => 1) (g := fun R => (here R).card)
      (fun _ => hv) ⟨start,ht (i.kind .refl),dup⟩)
  let mates (v) := B.filter fun u => P.label G r u = P.label G r v
  have info {v} (a : v ∈ A) : v ∈ h b ∧ ∃ R, f v R := by
    obtain ⟨R,_,k⟩ := mem_biUnion.mp a
    exact ⟨(mem_inter.mp k).2,R,(mem_filter.mp (mem_inter.mp k).1).2⟩
  have dis : (↑A : Set V).PairwiseDisjoint mates := by
    intro u hu v hv ne
    obtain ⟨uh,R,pr⟩ := info hu
    obtain ⟨vh,L,pl⟩ := info hv
    exact Finset.disjoint_left.mpr fun w a c => ne (Rep.distinct m sel i.few.1 pr.rep pl.rep uh vh
      ((mem_filter.mp a).2.symm.trans (mem_filter.mp c).2))
  have le : A.card * 3 ≤ B.card := by
    have sub : A.biUnion mates ⊆ B := biUnion_subset.mpr fun _ _ => filter_subset ..
    apply le_trans _ (card_le_card sub)
    rw [card_biUnion dis,← smul_eq_mul,← sum_const]
    refine sum_le_sum fun v hv => ?_
    obtain ⟨_,R,q⟩ := info hv
    obtain ⟨L,size,all⟩ := Rep.three m sel q.rep
    apply size.trans (card_le_card ?_)
    intro u hu
    obtain ⟨eq,R,p⟩ := all u hu
    obtain ⟨s,path,J,dec,W,y,k⟩ := p
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨_,ht (k.kind path),mem_filter.mpr ⟨mem_univ _,k.kind path⟩⟩,eq⟩
  by_contra no
  have small : B.card ≤ types.card * 3 := by
    apply card_biUnion_le.trans
    rw [← smul_eq_mul,← sum_const]
    refine sum_le_sum fun v _ => ?_
    exact le_of_not_gt fun big => no ⟨v,rows v,big,fun _ a => (mem_filter.mp a).2⟩
  omega

#print axioms four_reps
end ThreeEdges.Support.Policy
