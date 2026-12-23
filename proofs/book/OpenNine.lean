import NineExposure

/-! # Neither tip of a nine can sit in an extendible four on its side -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

variable {A B L U : Finset V} {a c : V} {F : SimpleGraph V} [DecidableRel F.Adj]

open LowTriangle
variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (cur : (P.chosen G r).current K s)
    (j : Witness G (s b) J W) (nine : W.card = 9) (none : slack G (s b) J W = ∅)
include m sel cur j nine none

theorem exposed (d : LowTriangle J W T x y) (f : Face G (s b) R) : x ∉ R := by
  classical
  intro xr
  have one : (slack G (s b) J W).card ≤ 1 := by simp [none]
  have p := (cur.1.1.1 b).1
  have cap := capJ m cur j
  obtain ⟨hx,hy⟩ := d.tip_high j.critical cap
  have rx := release_high m cur j hx
  have ry := release_high m cur j hy
  have inc : R ⊆ W := fun _ h => j.high_contacts p (m.degree_le x) d.hx hx.2.ge
    f.sub f.four xr h
  have eq := d.four_tip inc f.four.card_eq (fun _ hi _ hj ne =>
    induced_of_slack m cur j one (inc hi) (inc hj) (f.four.isClique hi hj ne))
    xr (cap _ d.hx)
  subst R
  obtain ⟨w,hw⟩ := f.extendsTo
  have q := rx.face m cur.1.1.1
  have wq := opposite_mem cur.1.1.1 f xr hw
  have miss : ∀ v ∈ anchors G (s (!b)) x, ¬ G.Adj y v := by
    intro v vq yv
    have same := p.opp_coincide m.degree_le ry.1 ry.2 q.sub q.four vq yv
    have cy : Completes G (anchors G (s (!b)) x) y := by
      rw [same]
      exact fun _ h => (mem_anchors.mp h).2
    exact d.missing (high_edge m cur j hx ry.1
      (release_sees m sel cur.1.1 rx _ (mem_carrier.mpr (.inr cy)) d.ne.symm))
  have cx : Completes G (anchors G (s (!b)) x) x := fun _ h => (mem_anchors.mp h).2
  have dis := p.disj.mono f.sub q.sub
  have yo := Finset.disjoint_left.mp p.disj ry.1
  have tri : G.IsNClique 3 T := ⟨fun _ h _ k ne => j.edges (d.clique _ h _ k ne),d.size⟩
  have small := small_corner m tri q.four dis (f.four.insert hw) cx
    (fun _ h => j.edges (d.second _ h)) d.ne.symm (fun h => yo (q.sub h)) miss
  have h : Corner G J (s b) (s (!b)) W T x y w := by
    refine ⟨m,p,(cur.1.1.1 b).2,j,d,hx,yo,f.sub,⟨f.four,q.four,dis,xr,wq,cx,hw,small⟩,
      miss,?_⟩
    exact fun _ h _ k e => d.no_cross k h (induced_of_slack m cur j one
      (mem_filter.mp (d.low k)).1 (mem_sdiff.mp h).1 e)
  exact h.impossible nine

theorem clear_nine (d : LowTriangle J W T x y) : P.clear G s b x :=
  fun _ f _ => exposed m sel cur j nine none d f

#print axioms exposed
end ThreeEdges.Support.Policy
