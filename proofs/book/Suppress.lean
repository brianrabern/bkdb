import DetachFour

/-! # Suppress the original detachable interiors, leaving all other contacts intact -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

variable {A B L U : Finset V} {a c : V} {F : SimpleGraph V} [DecidableRel F.Adj]


structure Strip (J : SimpleGraph V) [DecidableRel J.Adj] (W U : Finset V)
    (F : SimpleGraph V) [DecidableRel F.Adj] : Prop where
  source : CriticalOn J W
  added : ∀ u v, F.Adj u v → J.Adj u v ∨ (u ∈ W ∧ degIn J W u = 5)
  critical : CriticalOn F (W \ U)
  cap : ∀ v ∈ W \ U, degIn F (W \ U) v ≤ 5
  liftOre : FiveOreOn F (W \ U) → FiveOreOn J W
  restore : U = ∅ → F = J
  contacts : ∀ v ∈ W \ U, anchors F (W \ U) v = anchors J W v ∨
    (degIn J W v = 5 ∧ degIn F (W \ U) v = 4 ∧ ∃ z ∈ U, J.Adj v z)

omit [Fintype V] in
theorem strip_exists (J : SimpleGraph V) [DecidableRel J.Adj] (W U : Finset V)
    (h : CriticalOn J W) (cap : ∀ v ∈ W, degIn J W v ≤ 5) (cover : CoveredByFours J W U) :
    ∃ (F : SimpleGraph V) (_ : DecidableRel F.Adj), Strip J W U F := by
  classical
  rcases U.eq_empty_or_nonempty with rfl | ⟨u,hu⟩
  · refine ⟨J,_,h,fun _ _ e => .inl e,?_,?_,?_,fun _ => rfl,?_⟩ <;> simp [h]
    exact cap
  obtain ⟨x,y,L,T,p,four,_,sub⟩ := cover _ hu
  let A := insert x (insert y L)
  let H := J ⊔ edge x y
  have j := p.ore_join h
  have crit : CriticalOn H A := p.edge_critical h
  have bound := (j.critical_caps crit (p.split_critical h) cap).1
  have small : A.card < W.card := card_lt_card p.smaller
  obtain ⟨F,dec,f⟩ := strip_exists H A (U \ T) crit bound (covered_after h cap p four cover)
  have eq : W \ U = A \ (U \ T) := by
    rw [p.cover]
    change (A ∪ T) \ U = _
    have dis : Disjoint A T := j.disjoint
    ext v
    simp only [mem_sdiff,mem_union]
    have far : v ∈ A → v ∉ T := fun k => Finset.disjoint_left.mp dis k
    grind
  obtain ⟨hx,hy,_,_,_,_,dx,dy,_⟩ := j.critical_degrees crit (p.split_critical h)
    (cap _ p.hx) (cap _ p.hy)
  have added : ∀ u v, F.Adj u v → J.Adj u v ∨ (u ∈ W ∧ degIn J W u = 5) := by
    intro u v e
    by_cases ux : u = x
    · subst u
      exact .inr ⟨p.hx,hx⟩
    by_cases uy : u = y
    · subst u
      exact .inr ⟨p.hy,hy⟩
    rcases f.added u v e with old | ⟨ua,hi⟩
    · simp [H,sup_adj,edge_adj,ux,uy] at old
      exact .inl old
    exact .inr ⟨p.subset ua,(j.deg_edge_interior ua ux uy).trans hi⟩
  refine ⟨F,dec,⟨h,added,eq.symm ▸ f.critical,?_,?_,fun e => (by simp [e] at hu),?_⟩⟩
  · rw [eq]
    exact f.cap
  · rw [eq]
    exact fun ore => .join j (f.liftOre ore) (split_five h p four)
  rw [eq]
  intro v hv
  have va := (mem_sdiff.mp hv).1
  have casesV := f.contacts v hv
  have old {z} (low : degIn H A z = 4) (hz : z ∈ A \ (U \ T)) :
      degIn F (A \ (U \ T)) z = 4 := by
    rcases f.contacts z hz with same | bad
    · exact (congrArg Finset.card same).trans low
    exact (by have := bad.1; omega)
  by_cases vx : v = x
  · subst v
    obtain ⟨z,zt,xz⟩ := j.first
    exact .inr ⟨hx,old dx hv,z,sub zt,xz⟩
  by_cases vy : v = y
  · subst v
    obtain ⟨z,zt,yz⟩ := j.second
    exact .inr ⟨hy,old dy hv,z,sub zt,yz⟩
  have same : anchors H A v = anchors J W v := by
    apply eq_of_subset_of_card_le _ (j.deg_edge_interior va vx vy).le
    intro z hz
    obtain ⟨za,e⟩ := mem_anchors.mp hz
    exact mem_anchors.mpr ⟨p.subset za,((j.edge_child _ va _ za).mp e).resolve_right
      (fun h => h.elim (fun k => vx k.1) (fun k => vy k.1))⟩
  rcases casesV with keep | ⟨hi,lo,z,zu,vz⟩
  · exact .inl (keep.trans same)
  obtain ⟨inU,out⟩ := mem_sdiff.mp zu
  have zw := (cover z inU)
  obtain ⟨_,_,_,_,q,_,zb,_⟩ := zw
  have za : z ∈ A := (mem_union.mp (j.support.le (q.rsub zb))).resolve_right out
  exact .inr ⟨(j.deg_edge_interior va vx vy).trans hi,lo,z,inU,
    (mem_anchors.mp (same.le (mem_anchors.mpr ⟨za,vz⟩))).2⟩
termination_by W.card

noncomputable def interiors (J : SimpleGraph V) (W : Finset V) := by
  classical
  exact W.filter (Interior J W)

omit [Fintype V] in
theorem original_strip (h : CriticalOn J W) (cap : ∀ v ∈ W, degIn J W v ≤ 5) :
    ∃ (F : SimpleGraph V) (_ : DecidableRel F.Adj), Strip J W (interiors J W) F := by
  classical
  apply strip_exists _ _ _ h cap
  intro v hv
  obtain ⟨x,y,L,T,p,four,vt⟩ := (mem_filter.mp hv).2
  exact ⟨_,_,_,_,p,four,vt,fun _ k => mem_filter.mpr ⟨p.rsub k,_,_,_,_,p,four,k⟩⟩

#print axioms original_strip
end ThreeEdges.Support.Policy
