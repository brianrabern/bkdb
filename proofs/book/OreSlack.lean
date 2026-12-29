import WitnessBoard
import ClosedTriangle
import OrePeel
import SplitHighs

/-! # At most one low can release above order nine, without a list of forms -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [dec : DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

variable {A B L U : Finset V} {a c : V} {F : SimpleGraph V} [DecidableRel F.Adj]


open LowTriangle

/-- A potential release sees a clique of highs, closed under high adjacency. -/
structure Eligible (J : SimpleGraph V) [dec : DecidableRel J.Adj] (W : Finset V) (v : V) : Prop where
  low : v ∈ lowPart J 4 W
  closed : ClosedAt J W v
  together : ∀ a c, HighAt J W a → HighAt J W c → a ≠ c → J.Adj v a → J.Adj v c → J.Adj a c

section
variable (d : LowTriangle J W T x y) (h : CriticalOn J W) (cap : ∀ v ∈ W, degIn J W v ≤ 5)
include d h cap

omit [Fintype V] in
theorem Eligible.outside (e : Eligible J W v) : v ∈ rest W T x y := by
  classical
  obtain ⟨hx,hy⟩ := d.tip_high h cap
  exact (d.low_cases h cap e.low).resolve_left fun vt =>
    d.missing (e.together x y hx hy d.ne (d.first _ vt).symm (d.second _ vt).symm)

variable [DecidableRel (reduced J W T x y).Adj]

omit [Fintype V] in
theorem Eligible.descend (e : Eligible J W v) :
    Eligible (reduced J W T x y) (insert x (rest W T x y)) v := by
  have j := d.reverse_join h
  have vr := e.outside d h cap
  refine ⟨mem_filter.mpr ⟨mem_insert_of_mem vr,
    (j.deg_split_interior vr).symm.trans (mem_filter.mp e.low).2⟩,?_,?_⟩
  · intro a c ha hc va ac
    obtain ⟨ar,ah⟩ := (d.reduced_high h cap).mp ha
    obtain ⟨cr,ch⟩ := (d.reduced_high h cap).mp hc
    exact (j.interior _ vr _ cr).mpr
      (e.closed a c ah ch ((j.interior _ vr _ ar).mp va) ((j.interior _ ar _ cr).mp ac))
  intro a c ha hc ne va vc
  obtain ⟨ar,ah⟩ := (d.reduced_high h cap).mp ha
  obtain ⟨cr,ch⟩ := (d.reduced_high h cap).mp hc
  exact (j.interior _ ar _ cr).mpr
    (e.together a c ah ch ne ((j.interior _ vr _ ar).mp va) ((j.interior _ vr _ cr).mp vc))

omit cap [Fintype V] [DecidableRel (reduced J W T x y).Adj] in
theorem nine_clique (nine : W.card = 9) :
    CliqueOn J (rest W T x y) := by
  have eq := d.size_reduction h
  have cl := (d.critical h).five_clique (by omega)
  intro u hu v hv ne
  exact ((d.reverse_join h).interior u hu v hv).mp
    (cl _ (mem_insert_of_mem hu) _ (mem_insert_of_mem hv) ne)

omit cap [Fintype V] in
theorem nine_single (nine : W.card = 9) (vr : v ∈ rest W T x y)
    (ha : HighAt J W a) (hc : HighAt J W c) (va : J.Adj v a) (vc : J.Adj v c) : a = c := by
  have sep := (d.reverse_join h).separate _ vr
  rcases d.nine_high h nine ha with rfl | rfl <;>
    rcases d.nine_high h nine hc with rfl | rfl <;> first
    | rfl
    | exact (sep va.symm vc.symm).elim
    | exact (sep vc.symm va.symm).elim

omit [Fintype V] in
/-- At the first split above nine, a possible low must see the new
tip which receives the old high. That adjacent pair has at most one
common neighbour. -/
theorem first_split (cl : HighClusters J W)
    (child : LowSplitOn (reduced J W T x y) (insert x (rest W T x y)))
    (nine : (insert x (rest W T x y)).card = 9)
    (ev : Eligible J W v) (eu : Eligible J W u) : v = u := by
  classical
  let H := reduced J W T x y
  let S := insert x (rest W T x y)
  have j := d.reverse_join h
  have ch := d.critical h
  have bound := d.cap h cap
  have l := d.cluster_reduce h cap cl
  obtain ⟨U,a,c,t,_,_⟩ := (child.ore.has_terminal bound l.covered).resolve_left
    (fun f => by have := f.1; omega)
  have xl : x ∈ lowPart H 4 S :=
    mem_filter.mpr ⟨mem_insert_self ..,(d.degrees h (cap _ d.hx) (cap _ d.hy)).2.2.2.2.1⟩
  -- A body vertex misses the old triangle. If x lay in that triangle,
  -- its two tips would each gain a high neighbour invisible from the body.
  have xr := (t.low_cases ch bound xl).resolve_left (by
    intro xt
    have old := ev.descend d h cap
    have vr := ev.outside d h cap
    have body := old.outside t ch bound
    obtain ⟨q,hq,vq⟩ := child.low_sees_high (by omega) _ old.low
    obtain ⟨qr,qh⟩ := (d.reduced_high h cap).mp hq
    have e := (j.interior _ vr _ qr).mp vq
    have xq : H.Adj x q := by
      rcases t.nine_high ch nine hq with rfl|rfl
      · exact (t.first _ xt).symm
      · exact (t.second _ xt).symm
    obtain ⟨hx,hy⟩ := d.tip_high h cap
    have xv : H.Adj x v := by
      apply (j.split _ vr).mpr
      rcases (j.split _ qr).mp xq with a|a
      · exact .inl (ev.closed q x qh hx e a.symm).symm
      · exact .inr (ev.closed q y qh hy e a.symm).symm
    have mem : v ∈ anchors H S x := mem_anchors.mpr ⟨(mem_sdiff.mp body).1,xv⟩
    rw [t.neighbors xt] at mem
    exact (mem_sdiff.mp body).2 (mem_erase.mp mem).2)
  obtain ⟨z,hz,xz⟩ := child.low_sees_high (by omega) x xl
  obtain ⟨zr,zh⟩ := (d.reduced_high h cap).mp hz
  obtain ⟨hx,hy⟩ := d.tip_high h cap
  have both {i} (ih : HighAt J W i) (iz : J.Adj i z)
      {w} (e : Eligible J W w) : J.Adj i w ∧ J.Adj z w := by
    have wr := e.outside d h cap
    have old := e.descend d h cap
    have wx := nine_clique t ch nine w (old.outside t ch bound) x xr (fun eq => j.x_out (eq ▸ wr))
    obtain ⟨r,hr,er⟩ := child.low_sees_high (by omega) _ old.low
    obtain ⟨rr,rh⟩ := (d.reduced_high h cap).mp hr
    have wr' := (j.interior _ wr _ rr).mp er
    have iw : J.Adj i w := by
      rcases (j.split _ wr).mp wx.symm with p | p
      · have ir := e.together x r hx rh (fun eq => j.x_out (eq.symm ▸ rr)) p.symm wr'
        have same := nine_single t ch nine xr hr hz ((j.split _ rr).mpr (.inl ir)) xz
        subst r
        exact (e.closed z i zh ih wr' iz.symm).symm
      have ir := e.together y r hy rh (fun eq => j.y_out (eq.symm ▸ rr)) p.symm wr'
      have same := nine_single t ch nine xr hr hz ((j.split _ rr).mpr (.inr ir)) xz
      subst r
      exact (e.closed z i zh ih wr' iz.symm).symm
    exact ⟨iw,(e.closed i z ih zh iw.symm iz).symm⟩
  have pairs := (LowSplitOn.split d h cap child).adjacent_highs
  rcases (j.split _ zr).mp xz with p | p
  · exact pairs x z hx zh p v (mem_filter.mp ev.low).1 u (mem_filter.mp eu.low).1
      (both hx p ev).1 (both hx p ev).2
      (both hx p eu).1 (both hx p eu).2
  exact pairs y z hy zh p v (mem_filter.mp ev.low).1 u (mem_filter.mp eu.low).1
    (both hy p ev).1 (both hy p ev).2
    (both hy p eu).1 (both hy p eu).2
end

omit [Fintype V] in
theorem unique_low (l : LowSplitOn J W) (cl : HighClusters J W) (big : 9 < W.card)
    (ev : Eligible J W v) (eu : Eligible J W u) : v = u := by
  classical
  revert dec
  induction l with
  | five sz _ => omega
  | @split J W T x y inst d h cap child ih =>
    intro de cl ev eu
    have same : de = inst := Subsingleton.elim _ _
    subst de
    have sz := d.size_reduction h
    have := child.ore.order
    by_cases nine : (insert x (rest W T x y)).card = 9
    · exact first_split d h cap cl child nine ev eu
    exact ih (by omega) (d.cluster_reduce h cap cl) (ev.descend d h cap) (eu.descend d h cap)

#print axioms unique_low
end ThreeEdges.Support.Policy
