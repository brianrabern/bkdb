import TerminalTip

/-! # At nine a release in the remaining four fixes the opposite pair -/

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

omit [Fintype V] in
theorem nine_rows (h : CriticalOn J W) (nine : W.card = 9) (d : LowTriangle J W T x y)
    (vr : v ∈ rest W T x y) : J.Adj x v ∨ J.Adj y v := by
  classical
  have eq := d.size_reduction h
  have cl := (d.critical h).five_clique (by omega)
  have ne : x ≠ v := fun e => (mem_sdiff.mp vr).2 (e ▸ mem_insert_self ..)
  exact ((d.reverse_join h).split _ vr).mp (cl _ (mem_insert_self ..) _ (mem_insert_of_mem vr) ne)

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (cur : (P.chosen G r).current K s) (j : Witness G (s b) J W)
include m sel cur j

theorem same_row (nine : W.card = 9) (d : LowTriangle J W T x y)
    (ar : a ∈ rest W T x y) (ra : Release G (s b) a) (xa : J.Adj x a)
    (vr : v ∈ rest W T x y) (rv : Release G (s b) v) : J.Adj x v := by
  classical
  by_cases eq : a = v
  · exact eq ▸ xa
  have hx := (d.tip_high j.critical (capJ m cur j)).1
  have av := nine_clique d j.critical nine _ ar _ vr eq
  have ne : x ≠ v := fun e => (mem_sdiff.mp vr).2 (e ▸ mem_insert_self ..)
  exact high_edge m cur j hx rv.1 (link m cur sel (release_high m cur j hx) rv ra ne
    (j.edges xa).symm (j.edges av))

theorem terminal_nine (sink : Sink (P.Move G r K b) s) (nine : W.card = 9)
    (d : LowTriangle J W T x y) (ar : a ∈ rest W T x y) (ra : Release G (s b) a)
    (xa : J.Adj x a) (mx : P.Movable G s b x) (ma : P.Movable G s b a) :
    Nonempty (ThreeEdges.Terminal G (W.erase x) (slack G (s b) J W) x) := by
  classical
  have out : a ∉ T := fun h => (mem_sdiff.mp ar).2 (mem_insert_of_mem (mem_insert_of_mem h))
  obtain ⟨p,miss⟩ := tip_walk m sel cur j sink d ra xa out (.inr nine) mx ma
  have cap := capJ m cur j
  have hy := (d.tip_high j.critical cap).2
  have bound := (d.degrees j.critical (cap _ d.hx) (cap _ d.hy)).2.2.1
  refine ⟨⟨p,T,d.size,?_,fun _ hv _ hu ne => j.edges (d.clique _ hv _ hu ne),?_,miss,
    .inr ⟨y,mem_erase.mpr ⟨d.ne.symm,d.hy⟩,?_,?_,?_,anchors J (rest W T x y) x,bound.le,?_⟩⟩⟩
  · exact fun _ k => mem_anchors.mpr ⟨mem_erase.mpr ⟨(d.first _ k).ne.symm,
      (mem_filter.mp (d.low k)).1⟩,j.edges (d.first _ k)⟩
  · intro v hv
    rw [insert_erase d.hx]
    obtain ⟨_,no,deg⟩ := ore_triangle_fixed m cur j sel d hv
    exact ⟨no,deg.le⟩
  · exact fun _ k => mem_anchors.mpr ⟨mem_erase.mpr ⟨(d.first _ k).ne.symm,
      (mem_filter.mp (d.low k)).1⟩,j.edges (d.second _ k)⟩
  · intro h
    have := (mem_filter.mp (mem_filter.mp h).1).2
    have := hy.2
    omega
  · rw [insert_erase d.hx]
    exact j.upper (cur.1.1.1 b).1 (m.degree_le _) d.hy
  intro v hv vt vy no
  obtain ⟨vx,vw⟩ := mem_erase.mp hv
  have vr : v ∈ rest W T x y := mem_sdiff.mpr ⟨vw,by simp [vx,vy,vt]⟩
  have missX : ¬ J.Adj x v := fun e => no (mem_anchors.mpr ⟨vr,e⟩)
  have nr : ¬ Release G (s b) v := fun rv =>
    missX (same_row m sel cur j nine d ar ra xa vr rv)
  have fx : v ∈ fixed G s b := mem_filter.mpr ⟨j.sub vw,nr⟩
  obtain ⟨lo,eq⟩ := fixed_low m cur.1.1.1 j vw fx
  rw [insert_erase d.hx]
  exact ⟨(j.edges ((nine_rows j.critical nine d vr).resolve_left missX)).symm,
    fun h => nr (mem_filter.mp h).2,((congrArg Finset.card eq).symm.trans lo).le⟩

#print axioms terminal_nine
end ThreeEdges.Support.Policy
