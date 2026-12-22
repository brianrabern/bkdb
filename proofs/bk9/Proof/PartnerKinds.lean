import LabelTests

/-! # XIII §1. Intersecting terminal triangles at a candidate

The tips and witnesses in the comparison need not occur at the same
state. For a protected partner the fixed book already determines it.
-/
namespace BK9.V3.Slots
open Finset SimpleGraph HighLabels BK9.V3.Partition
variable {A N V : Type*} [DecidableEq V] [Fintype V]
    {F : Restriction A N V} {G J I : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj] [DecidableRel I.Adj]
    {s t : A} {S T W U : Finset V} {P Q : Finset (Finset V)}
    {x y z : V} {X Y Z : N} {M : MovingFamily G F}

/-- A moving terminal is recorded with the original witness and both
candidate indices. No assignment has been selected. -/
structure MovingTerminal (M : MovingFamily G F) (s : A) (J : SimpleGraph V)
    [DecidableRel J.Adj] (S : Finset V) (P : Finset (Finset V))
    (T : Finset V) (x y : V) (X Y : N) : Prop where
  occurs : M.occurs s J S P
  triangle : LowTriangle J S T x y
  left : x ∈ F.family.pool X
  right : y ∈ F.family.pool Y

namespace MovingFamily
variable (occ : M.occurs s J S P) (d : LowTriangle J S T x y)
    (occ' : M.occurs t I W Q) (d' : LowTriangle I W U x z)
include occ d

omit [DecidableRel I.Adj] in
theorem tip_or_label : (∃ Y, y ∈ F.family.pool Y) ∨ insert y T ∈ P := by
  have hy := (M.tips occ d).2
  by_cases mark : ∃ R ∈ P, y ∈ R
  · obtain ⟨R,hR,yR⟩ := mark
    obtain ⟨sub,size,cl⟩ := (M.inputs occ).labels.fours _ hR
    exact .inr ((d.swap.four_tip sub size cl yR hy.2.le) ▸ hR)
  obtain ⟨n,_,yn⟩ := (M.positions occ).moving (x := y)
    ⟨hy,fun R hR yR => mark ⟨R,hR,yR⟩⟩
  exact .inl ⟨n,yn⟩

include occ' d'

theorem intersecting_rows : (T ∩ U).Nonempty := by
  have sub : T ∪ U ⊆ anchors G (F.H s) x :=
    union_subset (M.pair_fixed occ d s).1 (M.pair_fixed occ' d' s).1
  have hx := (M.tips occ d).1
  rw [← M.high_contacts occ hx] at sub
  have le := (card_le_card sub).trans hx.2.le
  have := card_union_add_card_inter T U
  have := d.size
  have := d'.size
  exact card_pos.mp (by omega)

theorem protected_unique (test : LabelTests M) (pool : x ∈ F.family.pool X)
    (label : insert y T ∈ P) : y = z := by
  obtain ⟨u,hu⟩ := intersecting_rows occ d occ' d'
  obtain ⟨ut,uu⟩ := mem_inter.mp hu
  rcases tip_or_label occ' d' with ⟨k,zk⟩ | other
  · exact (Finset.disjoint_left.mp (test.moving occ label occ' d' pool zk)
      (mem_insert_of_mem ut) uu).elim
  rcases test.fixed occ occ' label other with eq | dis
  · have mem : y ∈ insert z U := eq ▸ mem_insert_self ..
    exact (mem_insert.mp mem).resolve_right fun h => (M.apart
      (show M.pair s x y from ⟨J,_,S,P,T,occ,d⟩)).2 ((M.inputs occ').witness.edges (d'.first _ h))
  exact (Finset.disjoint_left.mp dis (mem_insert_of_mem ut) (mem_insert_of_mem uu)).elim

end MovingFamily
end BK9.V3.Slots
