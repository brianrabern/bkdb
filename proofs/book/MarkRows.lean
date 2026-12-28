import HighPartition

/-! # Read the partition of the highs directly from the release rows -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}


structure Marking (F : SimpleGraph V) [DecidableRel F.Adj] (X Z B : Finset V)
    (tri : V → Finset V) : Prop where
  marked : Z ⊆ tops F X
  data : ∀ z ∈ Z, tri z ⊆ lowsOf F X ∧ tri z ⊆ B ∧ F.IsNClique 3 (tri z) ∧
    ∀ v ∈ tri z, F.Adj z v

theorem Reserved.mark (d : P.Reserved G s b J W R) :
    ∃ x T, (∃ y, R = {x,y} ∧ x ≠ y ∧ HighAt J W x ∧ HighAt J W y) ∧
      J.IsNClique 3 T ∧ T ⊆ fixed G s b ∧
      ∀ v ∈ T, v ∈ W ∧ J.Adj x v ∧ degIn J W v = 4 := by
  obtain ⟨x,y,eq,ne,_,sx,sy,_,_,T,cl,_,fx,low⟩ := d
  refine ⟨x,T,⟨y,eq,ne,sx,sy⟩,cl,fx,?_⟩
  intro v hv
  obtain ⟨vw,e,lo,_⟩ := low v hv
  exact ⟨vw,e,lo⟩

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (cur : (P.chosen G r).current K s) (j : Witness G (s b) J W)
include m cur j

local notation "H" => tops J W
local notation "row" => releaseGroup G (s b)

theorem top_high (hx : x ∈ H) : HighAt J W x :=
  have vw := (mem_sdiff.mp hx).1
  have ne : degIn J W x ≠ 4 := fun e => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨vw,e⟩)
  have := j.critical.min_degree vw
  have := capJ m cur j x vw
  ⟨vw,by omega⟩

omit m cur j [Fintype V] in
theorem in_tops (s : HighAt J W x) : x ∈ tops J W :=
  mem_sdiff.mpr ⟨s.1,fun h => by have := (mem_filter.mp h).2; have := s.2; omega⟩

theorem row_edge (hx : x ∈ H) (hy : y ∈ H) :
    y ∈ row x ↔ y = x ∨ J.Adj x y := by
  classical
  have k := top_high m cur j hx
  have l := top_high m cur j hy
  have ry := release_high m cur j l
  exact ⟨fun e => (mem_filter.mp e).2.2.imp_right (high_edge m cur j k ry.1),
    fun e => mem_filter.mpr ⟨ry.1,ry,e.imp_right fun a => j.edges a⟩⟩

include sel in
theorem row_eq (hx : x ∈ H) (hy : y ∈ H) (e : J.Adj x y) : row x = row y := by
  have rx := release_high m cur j (top_high m cur j hx)
  have ry := release_high m cur j (top_high m cur j hy)
  have g := j.edges e
  rw [sel.read_group m cur rx rfl,sel.read_group m cur ry rfl,
    sel.separated.common s cur b x y rx ry g]

include sel in
theorem mark_rows [Nonempty V] :
    ∃ A I Z tri, HighPartition J H A I Z ∧ Marking J W Z (W ∩ fixed G s b) tri ∧
      ∀ x ∈ A, P.Live G s b J W x := by
  classical
  let res := P.Reserved G s b J W
  choose! mark tri mate cl fx low using fun R (d : res R) => Reserved.mark d
  let A := (H).filter fun x => P.Live G s b J W x
  let Z := (H).filter fun x => res (row x) ∧ mark (row x) = x
  let I := H \ (A ∪ Z)
  have dis : Disjoint A Z :=
    Finset.disjoint_left.mpr fun _ h k => (mem_filter.mp h).2.2.2 (mem_filter.mp k).2.1
  have act {x y} (hx : x ∈ H) (hy : y ∈ H) (e : J.Adj x y) (no : ¬ res (row x)) :
      x ∈ A := mem_filter.mpr ⟨hx,top_high m cur j hx,
        ⟨y,top_high m cur j hy,e⟩,no⟩
  have closed : ∀ x ∈ A, ∀ y ∈ H, J.Adj x y → y ∈ A := by
    intro x hx y hy e
    obtain ⟨xh,_,_,no⟩ := mem_filter.mp hx
    exact act hy xh e.symm (by rw [← row_eq m sel cur j xh hy e]; exact no)
  have pair : ∀ x ∈ Z, ∃ y ∈ I, J.Adj x y ∧ ∀ v ∈ H, J.Adj x v → v = y := by
    intro x hx
    obtain ⟨xh,rr,mx⟩ := mem_filter.mp hx
    obtain ⟨y,eq,ne,_,sy⟩ := mate _ rr
    rw [mx] at eq ne
    have yh := in_tops sy
    have e := ((row_edge m cur j xh yh).mp (by simp [eq])).resolve_left ne.symm
    have same := row_eq m sel cur j xh yh e
    refine ⟨y,mem_sdiff.mpr ⟨yh,?_⟩,e,?_⟩
    · intro k
      rcases mem_union.mp k with a | z
      · exact Finset.disjoint_left.mp dis (closed _ a _ xh e.symm) hx
      have my := (mem_filter.mp z).2.2
      rw [← same,mx] at my
      exact ne my
    intro v vh xv
    have k := (row_edge m cur j xh vh).mpr (.inr xv)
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
    have me := (row_edge m cur j xh xh).mpr (.inl rfl)
    rw [eq] at me
    simp [nm.symm] at me
    subst a
    have only : ∀ v ∈ H, J.Adj x v → mark (row x) = v := by
      intro v hv xv
      have k := (row_edge m cur j xh hv).mpr (.inr xv)
      rw [eq] at k
      exact (show v = mark (row x) by simpa [xv.ne.symm] using k).symm
    refine ⟨mem_filter.mpr ⟨hy,?_⟩,fun v hv xv => (only v hv xv).symm.trans (only y hy e)⟩
    rw [← row_eq m sel cur j xh hy e]
    exact ⟨rr,only y hy e⟩
  intro x hx
  obtain ⟨xh,rr,mx⟩ := mem_filter.mp hx
  have data := low _ rr
  rw [mx] at data
  refine ⟨fun v hv => mem_filter.mpr ⟨(data v hv).1,(data v hv).2.2⟩,
    fun v hv => mem_inter.mpr ⟨(data v hv).1,fx _ rr hv⟩,cl _ rr,fun v hv => (data v hv).2.1⟩

#print axioms mark_rows
end ThreeEdges.Support.Policy
