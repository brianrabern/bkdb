import TwinTags

/-! # Even a blocked mate leaves a spare for a clear tip -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

variable {A B L U : Finset V} {a c : V} {F : SimpleGraph V} [DecidableRel F.Adj]


variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (cur : (P.chosen G r).current K s)
include m sel cur

/-- Two movable releases suffice, even if the rest of the row has
not been named. -/
theorem pair_domain (rx : Release G (s b) x) (ra : Release G (s b) a)
    (xa : G.Adj x a) (mx : P.Movable G s b x) (ma : P.Movable G s b a) :
    ∃ D U w, P.Domain G r K b D U s ∧ x ∈ U ∧ a ∈ U ∧ w ∈ U ∧ w ∈ s (!b) := by
  classical
  let R : Finset V := {x,a}
  have hx : x ∈ R := mem_insert_self ..
  have ha : a ∈ R := mem_insert_of_mem (mem_singleton_self _)
  have row : Row G (s b) R x := by
    intro v hv
    rcases mem_insert.mp hv with rfl | e
    · exact ⟨rx,.inl rfl⟩
    rw [mem_singleton.mp e]
    exact ⟨ra,.inr xa⟩
  have use (D T) (sub : T ⊆ s (!b)) (num : R.card ≤ T.card + 1)
      (dom : P.Domain G r K b D (R ∪ T) s) :
      ∃ D U w, P.Domain G r K b D U s ∧ x ∈ U ∧ a ∈ U ∧ w ∈ U ∧ w ∈ s (!b) := by
    have := one_lt_card.mpr ⟨x,hx,a,ha,xa.ne⟩
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < T.card by omega)
    exact ⟨_,_,w,dom,mem_union_left _ hx,mem_union_left _ ha,mem_union_right _ hw,sub hw⟩
  by_cases off : ∀ v ∈ R, P.clear G s b v
  · obtain ⟨T,sub,num,_,dom⟩ := sel.domain m cur hx
      (fun v hv => ⟨(row _ hv).1,off _ hv,(row _ hv).2⟩)
    exact use _ T (fun _ k => (mem_anchors.mp (sub k)).1) num dom
  push Not at off
  obtain ⟨v,hv,no⟩ := off
  have mov : P.Movable G s b v := by
    rcases mem_insert.mp hv with rfl | e
    · exact mx
    rw [mem_singleton.mp e]
    exact ma
  obtain ⟨T,sub,num,dom⟩ := sel.paired m cur hv (row.pivot sel m cur hx hv) (mov.resolve_left no) no
  exact use _ T (fun _ k => (mem_anchors.mp (sub k)).1) num dom

theorem solo_domain (rx : Release G (s b) x) (ra : Release G (s b) a)
    (xa : G.Adj x a) (mx : P.Movable G s b x)
    (cl : G.IsNClique 3 T) (sub : T ⊆ s b) (ax : a ∉ T) (see : ∀ v ∈ T, G.Adj x v) :
    ∃ D U w, P.Domain G r K b D U s ∧ x ∈ U ∧ w ∈ U ∧ w ∈ s (!b) := by
  classical
  by_cases ma : P.Movable G s b a
  · obtain ⟨D,U,w,dom,xu,_,wu,ws⟩ := pair_domain m sel cur rx ra xa mx ma
    exact ⟨D,U,w,dom,xu,wu,ws⟩
  let Q := anchors G (s (!b)) x
  let D := carrier G Q
  have cs := cur.1.1.1
  have q := rx.face m cs
  have same := sel.separated.common s cur b x a rx ra xa
  have ca : Completes G Q a := by
    unfold Q
    rw [same]
    exact fun _ h => (mem_anchors.mp h).2
  have small : ¬ Large G a := fun e => ma (.inr e)
  obtain ⟨id,six,_,w,wq,_,A,f,ha,out,_,_⟩ :=
    sel.twin m cur ra rx xa.symm small (fun e => ma (.inl e))
  rw [← same] at id six wq
  have cx : Completes G Q x := fun _ k => (mem_anchors.mp k).2
  have clear := mx.resolve_right (fun big => small ((big.five m (q.four.insert cx)
    (mem_insert_self ..) (mem_insert_of_mem wq)).five m (q.four.insert ca)
    (mem_insert_of_mem wq) (mem_insert_self ..)))
  obtain ⟨z,za⟩ := f.extendsTo
  have zq := opposite_mem cs f ha za
  have mob := mobile_of_clear m sel.best sel.backed cur.1.1 rx clear
  have xd : x ∈ D := id.ge (mem_insert_self ..)
  have ad : a ∈ D := id.ge (mem_insert_of_mem (mem_insert_self ..))
  have zd : z ∈ D := contained _ _ (same.ge zq)
  have zo := (mem_anchors.mp zq).1
  have far (v) (vs : v ∈ s b) (vx : v ≠ x) (va : v ≠ a) : v ∉ D := by
    intro k
    have vq := (mem_insert.mp ((mem_insert.mp (id.le k)).resolve_left vx)).resolve_left va
    exact Finset.disjoint_left.mp (cs b).1.disj vs (mem_anchors.mp vq).1
  have nx := outside_center m xd cl (Finset.disjoint_left.mpr fun v hv =>
    far _ (sub hv) (see _ hv).ne.symm (fun e => ax (e ▸ hv))) see
  have tri := f.four.erase_of_mem ha
  have dis : Disjoint (A.erase a) D := Finset.disjoint_left.mpr fun v hv =>
    far _ (f.sub (mem_of_mem_erase hv)) (fun e => out (e ▸ mem_of_mem_erase hv)) (mem_erase.mp hv).1
  have na := outside_center m ad tri dis (fun v hv =>
    f.four.isClique ha (mem_of_mem_erase hv) (mem_erase.mp hv).1.symm)
  have nz := outside_center m zd tri dis (fun v hv => za v (mem_of_mem_erase hv))
  have xz : x ≠ z := fun e => Finset.disjoint_left.mp (cs b).1.disj rx.1 (e.symm ▸ zo)
  have az : a ≠ z := (za a ha).ne.symm
  apply one_tag m sel cur rx mob six.card_eq
  apply spare_bit six.card_eq (insert_subset xd (insert_subset ad (singleton_subset_iff.mpr zd))) xa.ne xz az nx na nz
  intro v hv
  have vs : v ∈ s (!b) := (mem_pool _ _).mp hv |>.1
  have vq := (direct (P.splitSix G r) m sel.best sel.backed cur.1.1 mob rx).1 hv
  refine mem_sdiff.mpr ⟨contained _ _ vq,?_⟩
  have no := Finset.disjoint_right.mp (cs b).1.disj vs
  simp only [mem_insert,mem_singleton]
  rintro (rfl|rfl|rfl)
  · exact no rx.1
  · exact no ra.1
  have opt := (free_room m sel.best sel.backed cur.1 rx clear).2 _ hv
  apply (opt.1.1 b).1.left _ _ (f.four.insert za)
  simp only [exchange,↓reduceIte]
  exact insert_subset_insert _ (subset_erase.mpr ⟨f.sub,out⟩)

#print axioms solo_domain
end ThreeEdges.Support.Policy
