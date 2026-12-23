import OwnedTriangles

/-! # Read the partition of the suppressed highs directly from the release rows -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

variable {A B L U : Finset V} {a c : V} {F : SimpleGraph V} [DecidableRel F.Adj]

theorem Reserved.mark (d : P.Reserved G s b J W R) :
    ∃ x T, (∃ y, R = {x,y} ∧ x ≠ y ∧ Surviving J W x ∧ Surviving J W y) ∧
      J.IsNClique 3 T ∧ T ⊆ fixed G s b ∧
      ∀ v ∈ T, v ∈ W ∧ J.Adj x v ∧ degIn J W v = 4 ∧ ¬ Interior J W v := by
  obtain ⟨x,y,eq,ne,_,sx,sy,_,_,T,cl,_,fx,low⟩ := d
  refine ⟨x,T,⟨y,eq,ne,sx,sy⟩,cl,fx,?_⟩
  intro v hv
  obtain ⟨vw,e,lo,_,out⟩ := low v hv
  exact ⟨vw,e,lo,out⟩

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (cur : (P.chosen G r).current K s) (j : Witness G (s b) J W)
    (f : Strip J W (interiors J W) F)
include m cur j f

local notation "H" => tops F (coreSet J W)
local notation "row" => releaseGroup G (s b)

theorem top_high (hx : x ∈ H) : HighAt J W x :=
  let h := (f.survivor hx).1
  ⟨h.1,le_antisymm (capJ m cur j x h.1) h.2.1⟩

theorem row_edge (hx : x ∈ H) (hy : y ∈ H) :
    y ∈ row x ↔ y = x ∨ F.Adj x y := by
  classical
  have k := top_high m cur j f hx
  have l := top_high m cur j f hy
  rw [f.top_edge hx (f.top_iff.mp hy).1]
  have ry := release_high m cur j l
  exact ⟨fun e => (mem_filter.mp e).2.2.imp_right (high_edge m cur j k ry.1),
    fun e => mem_filter.mpr ⟨ry.1,ry,e.imp_right fun a => j.edges a⟩⟩

include sel in
theorem row_eq (hx : x ∈ H) (hy : y ∈ H) (e : F.Adj x y) : row x = row y := by
  have rx := release_high m cur j (top_high m cur j f hx)
  have ry := release_high m cur j (top_high m cur j f hy)
  have g := j.edges ((f.top_edge hx (f.top_iff.mp hy).1).mp e)
  rw [sel.read_group m cur rx rfl,sel.read_group m cur ry rfl,
    sel.separated.common s cur b x y rx ry g]

include sel in
theorem mark_rows [Nonempty V] :
    ∃ A I Z tri, HighPartition F H A I Z ∧ Marking F (coreSet J W) Z (W ∩ fixed G s b) tri ∧
      ∀ x ∈ A, P.Live G s b J W x := by
  classical
  let res := P.Reserved G s b J W
  choose! mark tri mate cl fx low using fun R (d : res R) => Reserved.mark d
  let A := (H).filter fun x => P.Live G s b J W x
  let Z := (H).filter fun x => res (row x) ∧ mark (row x) = x
  let I := H \ (A ∪ Z)
  have dis : Disjoint A Z :=
    Finset.disjoint_left.mpr fun _ h k => (mem_filter.mp h).2.2.2 (mem_filter.mp k).2.1
  have act {x y} (hx : x ∈ H) (hy : y ∈ H) (e : F.Adj x y) (no : ¬ res (row x)) :
      x ∈ A := mem_filter.mpr ⟨hx,(f.survivor hx).1,
        ⟨y,(f.survivor hy).1,(f.top_edge hx (f.top_iff.mp hy).1).mp e⟩,no⟩
  have closed : ∀ x ∈ A, ∀ y ∈ H, F.Adj x y → y ∈ A := by
    intro x hx y hy e
    obtain ⟨xh,_,_,no⟩ := mem_filter.mp hx
    exact act hy xh e.symm (by rw [← row_eq m sel cur j f xh hy e]; exact no)
  have pair : ∀ x ∈ Z, ∃ y ∈ I, F.Adj x y ∧ ∀ v ∈ H, F.Adj x v → v = y := by
    intro x hx
    obtain ⟨xh,rr,mx⟩ := mem_filter.mp hx
    obtain ⟨y,eq,ne,_,sy⟩ := mate _ rr
    rw [mx] at eq ne
    have yh := f.keep_high j.critical (capJ m cur j) sy
    have e := ((row_edge m cur j f xh yh).mp (by simp [eq])).resolve_left ne.symm
    have same := row_eq m sel cur j f xh yh e
    refine ⟨y,mem_sdiff.mpr ⟨yh,?_⟩,e,?_⟩
    · intro k
      rcases mem_union.mp k with a | z
      · exact Finset.disjoint_left.mp dis (closed _ a _ xh e.symm) hx
      have my := (mem_filter.mp z).2.2
      rw [← same,mx] at my
      exact ne my
    intro v vh xv
    have k := (row_edge m cur j f xh vh).mpr (.inr xv)
    simpa [eq,xv.ne.symm] using k
  refine ⟨A,I,Z,fun x => tri (row x),⟨filter_subset _ _,filter_subset _ _,rfl,dis,closed,
    pair,?_⟩,⟨filter_subset _ _,?_⟩,fun _ h => (mem_filter.mp h).2⟩
  · intro x hx y hy e
    obtain ⟨xh,no⟩ := mem_sdiff.mp hx
    have rr : res (row x) := by
      by_contra bad
      exact no (mem_union_left _ (act xh hy e bad))
    have nm : mark (row x) ≠ x := fun eq =>
      no (mem_union_right _ (mem_filter.mpr ⟨xh,rr,eq⟩))
    obtain ⟨a,eq,_,_,_⟩ := mate _ rr
    have me := (row_edge m cur j f xh xh).mpr (.inl rfl)
    rw [eq] at me
    simp [nm.symm] at me
    subst a
    have only : ∀ v ∈ H, F.Adj x v → mark (row x) = v := by
      intro v hv xv
      have k := (row_edge m cur j f xh hv).mpr (.inr xv)
      rw [eq] at k
      exact (show v = mark (row x) by simpa [xv.ne.symm] using k).symm
    refine ⟨mem_filter.mpr ⟨hy,?_⟩,fun v hv xv => (only v hv xv).symm.trans (only y hy e)⟩
    rw [← row_eq m sel cur j f xh hy e]
    exact ⟨rr,only y hy e⟩
  intro x hx
  obtain ⟨xh,rr,mx⟩ := mem_filter.mp hx
  have data := low _ rr
  rw [mx] at data
  have keep (v) (hv : v ∈ tri (row x)) := f.low_neighbour (data v hv).1
    (data v hv).2.2.1 (data v hv).2.2.2
  refine ⟨fun v hv => (keep v hv).1,
    fun v hv => mem_inter.mpr ⟨(data v hv).1,fx _ rr hv⟩,⟨?_,(cl _ rr).2⟩,?_⟩
  · intro v hv u hu ne
    exact (mem_anchors.mp ((keep v hv).2.ge (mem_anchors.mpr
      ⟨(data u hu).1,(cl _ rr).1 hv hu ne⟩))).2
  intro v hv
  exact (f.top_edge xh (mem_filter.mp (keep v hv).1).1).mpr (data v hv).2.1

#print axioms mark_rows
end ThreeEdges.Support.Policy
