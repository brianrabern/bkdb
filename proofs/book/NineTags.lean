import NineSpin

/-! # Every represented triangle was already represented at the start -/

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
variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
include m sel

theorem Rep.potential (p : P.Rep G r K b h x T) : (P.chosen G r).Potential G K b x := by
  obtain ⟨_,_,_,_,_,_,i⟩ := p
  exact i.pot m sel

theorem Rep.unique (p : P.Rep G r K b h x T) (q : P.Rep G r K b h x R) : T = R := by
  obtain ⟨s,ps,J,dec,W,y,i⟩ := p
  obtain ⟨t,pt,F,ins,U,z,k⟩ := q
  have hs := i.few.1
  have js := i.q.1
  have ts := k.q.1
  have inc : insert x R ⊆ s b := by
    refine insert_subset (js.sub i.d.hx) ?_
    intro v hv
    have vt := ts.sub (mem_filter.mp (k.d.low hv)).1
    have no := k.fixed m sel vt (k.sees _ hv)
    exact (spin_fixed m sel no ps).mpr ((spin_fixed m sel no pt).mp vt)
  have four := k.tri.insert k.sees
  classical
  have cap := capJ m hs js
  have sub : insert x R ⊆ W := fun _ a =>
    js.high_contacts (hs.1.1.1 b).1 (m.degree_le x) i.d.hx
      (i.d.tip_high js.critical cap).1.2.ge inc four (mem_insert_self ..) a
  have eq := i.d.four_tip sub four.card_eq (fun _ hv _ hw ne =>
    induced_of_slack m hs js (by simp [i.q.2.2.2]) (sub hv) (sub hw)
      (four.isClique hv hw ne)) (mem_insert_self ..) (cap _ i.d.hx)
  simpa [erase_insert i.d.x_out,erase_insert k.d.x_out] using
    congrArg (fun A : Finset V => A.erase x) eq.symm

theorem Rep.independent (p : P.Rep G r K b h x T) (q : P.Rep G r K b h y T) :
    ¬ G.Adj x y := by
  intro xy
  obtain ⟨s,ps,J,dec,W,z,i⟩ := p
  obtain ⟨_,_,_,_,_,_,k⟩ := q
  exact exposed m sel i.few.1 i.q.1 i.q.2.1 i.q.2.2.2 i.d
    ⟨fun _ a => i.q.1.sub (i.d.sub (insert_subset_insert _
      (subset_insert z T) a)),i.tri.insert i.sees,y,fun v hv => by
        rcases mem_insert.mp hv with rfl | l
        · exact xy.symm
        exact k.sees v l⟩ (mem_insert_self ..)

theorem Rep.three (p : P.Rep G r K b h x T) :
    ∃ L : Finset V, 3 ≤ L.card ∧ ∀ v ∈ L,
      P.label G r v = P.label G r x ∧ ∃ R, P.Rep G r K b h v R := by
  obtain ⟨s,path,J,dec,W,y,i⟩ := p
  obtain ⟨R,size,all⟩ := i.options m sel
  have out : x ∉ R := fun l => (all _ l).out (i.q.1.sub i.d.hx)
  refine ⟨insert x R,by rw [card_insert_of_notMem out]; omega,?_⟩
  intro w hw
  rcases mem_insert.mp hw with rfl | wr
  · exact ⟨rfl,T,i.rep path⟩
  have e := all w wr
  obtain ⟨F,ins,U,L,z,k⟩ := i.enter m sel e
  have edge := (mem_anchors.mp e.hit).2
  exact ⟨((pot_pair m sel (i.pot m sel) (k.pot m sel) edge.ne).mp edge).symm,
    L,k.rep (path.tail ⟨J,dec,W,T,x,y,w,i,e,rfl⟩)⟩

theorem Rep.distinct (cur : (P.chosen G r).current K h)
    (p : P.Rep G r K b h x T) (q : P.Rep G r K b h y R)
    (xh : x ∈ h b) (yh : y ∈ h b) (same : P.label G r x = P.label G r y) : x = y := by
  have lab := labels (F := P.chosen G r) m sel.best sel.backed (fun _ cs => cs.1)
    (fun _ cs _ _ off rx => mobile_of_clear m sel.best sel.backed cs.1 rx off) K b
  have px := p.potential m sel
  have yd := lab.own y (q.potential m sel)
  rw [← same] at yd
  have sub : insert x (insert y (P.label G r x ∩ h (!b))) ⊆ P.label G r x :=
    insert_subset (lab.own _ px) (insert_subset yd inter_subset_left)
  have ge := lab.four _ px h cur
  have size : (P.label G r x).card = 5 := by
    obtain ⟨s,_,J,dec,W,z,i⟩ := p
    rw [i.label m sel]
    have c : Completes G (anchors G (s (!b)) x) x := fun _ k => (mem_anchors.mp k).2
    obtain ⟨w,e⟩ := nine_trial m sel i.few.1 i.q.1 i.q.2.1 i.q.2.2.2 i.d
    exact ((e.rel.face m i.few.1.1.1.1).four.insert c).card_eq
  by_contra ne
  have a := card_le_card sub
  have dis := (cur.1.1.1 b).1.disj
  rw [card_insert_of_notMem (by simp [ne,Finset.disjoint_left.mp dis xh]),
    card_insert_of_notMem (by simp [Finset.disjoint_left.mp dis yh])] at a
  omega

#print axioms Rep.unique
#print axioms Rep.three
end ThreeEdges.Support.Policy
