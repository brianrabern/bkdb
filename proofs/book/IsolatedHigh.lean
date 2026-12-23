import TwinWings

/-! # An isolated high keeps the triangle and the pair it was born with -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Finite V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [dec : DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

variable {A B L U : Finset V} {a c : V} {F : SimpleGraph V} [DecidableRel F.Adj]

open LowTriangle

def IsolatedHigh (J : SimpleGraph V) [DecidableRel J.Adj] (W : Finset V) (a : V) :=
  HighAt J W a ∧ ∀ v, HighAt J W v → ¬ J.Adj a v

section
variable (d : LowTriangle J W T x y) (h : CriticalOn J W) (cap : ∀ v ∈ W, degIn J W v ≤ 5)
    [DecidableRel (reduced J W T x y).Adj]
include d h cap

omit [Finite V] in
theorem lift_triangle (t : LowTriangle (reduced J W T x y)
    (insert x (rest W T x y)) U a c) (out : x ∉ U) : LowTriangle J W U a c := by
  classical
  have k := d.reverse_join h
  have inside (v) (hv : v ∈ U) : v ∈ rest W T x y :=
    (mem_insert.mp (mem_filter.mp (t.low hv)).1).resolve_left (fun e => out (e ▸ hv))
  obtain ⟨ha,hc⟩ := t.tip_high (d.critical h) (d.cap h cap)
  obtain ⟨ar,ah⟩ := (d.reduced_high h cap).mp ha
  obtain ⟨cr,ch⟩ := (d.reduced_high h cap).mp hc
  exact ⟨t.size,fun v hv => mem_filter.mpr ⟨(mem_sdiff.mp (inside v hv)).1,
    (k.deg_split_interior (inside v hv)).trans (mem_filter.mp (t.low hv)).2⟩,
    fun u hu v hv ne => (k.interior _ (inside u hu) _ (inside v hv)).mp (t.clique _ hu _ hv ne),
    ah.1,ch.1,t.ne,mt (k.interior _ ar _ cr).mpr t.missing,
    fun _ hv => (k.interior _ ar _ (inside _ hv)).mp (t.first _ hv),
    fun _ hv => (k.interior _ cr _ (inside _ hv)).mp (t.second _ hv)⟩

omit [Finite V] in
theorem isolated_pair (iso : IsolatedHigh J W a) (side : a = x ∨ a = y)
    (l : LowSplitOn (reduced J W T x y) (insert x (rest W T x y))) :
    CliqueOn J (anchors J (rest W T x y) a) := by
  let F := reduced J W T x y
  let X := insert x (rest W T x y)
  have k := d.reverse_join h
  have low (v) (hv : v ∈ anchors J (rest W T x y) a) :
      v ∈ lowPart F 4 X ∧ F.Adj x v := by
    obtain ⟨vr,xv⟩ := mem_anchors.mp hv
    have vw := (mem_sdiff.mp vr).1
    have lo := h.min_degree vw
    have hi := cap _ vw
    have no : degIn J W v ≠ 5 := fun e => iso.2 v ⟨vw,e⟩ xv
    exact ⟨mem_filter.mpr ⟨mem_insert_of_mem vr,
      (k.deg_split_interior vr).symm.trans (by omega)⟩,(k.split _ vr).mpr (by rcases side with rfl|rfl; exact Or.inl xv; exact Or.inr xv)⟩
  have xl : x ∈ lowPart F 4 X :=
    mem_filter.mpr ⟨mem_insert_self ..,(d.degrees h (cap _ d.hx) (cap _ d.hy)).2.2.2.2.1⟩
  intro u hu v hv ne
  exact (k.interior _ (mem_anchors.mp hu).1 _ (mem_anchors.mp hv).1).mp
    (l.low_cliques _ (low _ hu).1 _ xl _ (low _ hv).1 ne (low _ hu).2.symm (low _ hv).2)

end

omit [Finite V] in
theorem isolated_shape (l : LowSplitOn J W) (iso : IsolatedHigh J W a) :
    ∃ U c, LowTriangle J W U a c ∧ CliqueOn J (anchors J (rest W U a c) a) := by
  classical
  revert dec
  induction l with
  | five size cl =>
    intro _ iso
    have := cl.degIn_add_one iso.1.1
    have := iso.1.2
    omega
  | @split J W T x y inst d h cap child ih =>
    intro de iso
    have same : de = inst := Subsingleton.elim _ _
    subst de
    rcases d.high_cases iso.1 with rfl | rfl | ar
    · exact ⟨_,_,d,isolated_pair d h cap iso (.inl rfl) child⟩
    · refine ⟨_,_,d.swap,?_⟩
      simpa only [LowTriangle.rest,insert_comm a x] using isolated_pair d h cap iso (.inr rfl) child
    have k := d.reverse_join h
    obtain ⟨hx,hy⟩ := d.tip_high h cap
    have miss : ¬ (reduced J W T x y).Adj x a := fun e =>
      ((k.split _ ar).mp e).elim (fun f => iso.2 x hx f.symm) (fun f => iso.2 y hy f.symm)
    have old : IsolatedHigh (reduced J W T x y) (insert x (rest W T x y)) a := by
      refine ⟨(d.reduced_high h cap).mpr ⟨ar,iso.1⟩,?_⟩
      intro z hz e
      obtain ⟨zr,zh⟩ := (d.reduced_high h cap).mp hz
      exact iso.2 _ zh ((k.interior _ ar _ zr).mp e)
    obtain ⟨U,c,t,cl⟩ := ih old
    have nt : x ∉ U := fun e => miss (t.first x e).symm
    refine ⟨U,c,lift_triangle d h cap t nt,?_⟩
    have inside {v} (hv : v ∈ anchors J (rest W U a c) a) :
        v ∈ rest W T x y ∧ v ∈ anchors (reduced J W T x y)
          (rest (insert x (rest W T x y)) U a c) a := by
      obtain ⟨vw,av⟩ := mem_anchors.mp hv
      obtain ⟨mem,out⟩ := mem_sdiff.mp vw
      have vr : v ∈ rest W T x y := mem_sdiff.mpr ⟨mem,by
        simp only [mem_insert]
        rintro (rfl|rfl|vt)
        · exact iso.2 _ hx av
        · exact iso.2 _ hy av
        exact d.no_cross vt ar av.symm⟩
      exact ⟨vr,mem_anchors.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem vr,out⟩,
        (k.interior _ ar _ vr).mpr av⟩⟩
    exact fun _ hu _ hv ne => (k.interior _ (inside hu).1 _ (inside hv).1).mp
      (cl _ (inside hu).2 _ (inside hv).2 ne)

#print axioms isolated_shape
end ThreeEdges.Support.Policy
