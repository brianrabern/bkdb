import FourContacts
import Partition.Extra

/-! # XIII §1. Fixed common rows lie off every H label -/
namespace BK9.V3.Slots
open Finset SimpleGraph HighLabels BK9.V3.Partition
variable {A N : Type*} {V : Type} [DecidableEq V] [Fintype V]
    {F : Restriction A N V} {G J : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj]
    {s : A} {S T B R : Finset V} {P : Finset (Finset V)}
    {x y z u v : V} {X Y Z : N} {M : MovingFamily G F} {L : Book V}

namespace MovingTerminal
variable (d : MovingTerminal M s J S P T x y X Y)
include d

theorem row_ends (ut : u ∈ T) : x ∈ anchors J S u :=
  mem_anchors.mpr ⟨d.triangle.hx,(d.triangle.first _ ut).symm⟩

theorem off_label (m : Reverse.Minimum G) (h : Primary G (F.H s) B) (fill : Filled (F.H s) B)
    (well : Well G (F.H s) L) (xo : Off L x) (yo : Off L y) (ut : u ∈ T) : Off L u := by
  intro i R a label ur
  have r := well.label _ _ _ label
  have w := (M.inputs d.occurs).witness
  have xR := xo _ _ _ label
  have yR := yo _ _ _ label
  have sub : T ⊆ R := by
    intro v vt
    by_cases eq : v = u
    · exact eq.symm ▸ ur
    exact w.third_on_four h (m.degree_le _) (mem_filter.mp (d.triangle.low ut)).1
      r.sub r.four ur (d.row_ends ut) (d.swap.row_ends ut) d.triangle.ne xR yR
      (mem_anchors.mpr ⟨(mem_filter.mp (d.triangle.low vt)).1,
        d.triangle.clique _ ut _ vt (Ne.symm eq)⟩)
      (d.triangle.first _ vt).ne.symm (d.triangle.second _ vt).ne.symm
  apply r.no_three_gain m h fill sub d.triangle.size
  intro v vt
  exact (w.two_beyond_four h (m.degree_le _) (mem_filter.mp (d.triangle.low vt)).1
    r.sub r.four (sub vt) (d.row_ends vt) (d.swap.row_ends vt) d.triangle.ne xR yR).1

end MovingTerminal

theorem MovingFamily.triple_off (occ : M.occurs s J S P)
    (h : Primary G (F.H s) B) (well : Well G (F.H s) L)
    (us : u ∈ S) (hx : x ∈ anchors J S u) (hy : y ∈ anchors J S u) (hz : z ∈ anchors J S u)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (xo : Off L x) (yo : Off L y) (zo : Off L z) :
    Off L u := by
  intro i R a label ur
  have r := well.label _ _ _ label
  exact zo _ _ _ label ((M.inputs occ).witness.third_on_four h (M.bound _) us
    r.sub r.four ur hx hy xy (xo _ _ _ label) (yo _ _ _ label) hz xz.symm yz.symm)

end BK9.V3.Slots
