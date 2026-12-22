import TriangleCut

/-! # Removing a triangle of lows and identifying its tips -/

namespace BK9.V3.LowTriangle
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S T : Finset V} {x y : V}

/-- The surviving vertices other than the identified tips. -/
abbrev rest (S T : Finset V) (x y : V) := S \ insert x (insert y T)

/-- Use x to represent the identified vertex. -/
abbrev reduced (G : SimpleGraph V) (S T : Finset V) (x y : V) :=
  foldGraph G S (rest S T x y) x

variable [DecidableRel G.Adj] (d : LowTriangle G S T x y) (h : CriticalOn G S)
include d h

theorem critical : CriticalOn (reduced G S T x y) (insert x (rest S T x y)) :=
  (d.ordered h).split_critical h

theorem reverse_join :
    OreJoin G S (G ⊔ edge x y) (insert x (insert y T))
      (reduced G S T x y) (rest S T x y) x y := (d.ordered h).ore_join h

theorem reverse_ore (ore : FiveOreOn (reduced G S T x y) (insert x (rest S T x y))) :
    FiveOreOn G S := .join (d.reverse_join h) (.five d.card_five d.restored) ore

theorem size_reduction : S.card = (insert x (rest S T x y)).card + 4 := by
  have eq := (d.reverse_join h).size
  rw [d.card_five] at eq
  omega

variable [DecidableRel (reduced G S T x y).Adj]

theorem potential_preserved :
    potential G S = potential (reduced G S T x y) (insert x (rest S T x y)) := by
  classical
  have eq := (d.reverse_join h).potential_join
  rw [(FiveOreOn.five d.card_five d.restored).potential_five] at eq
  omega

theorem edge_reduction :
    (G.induce (↑S : Set V)).edgeFinset.card =
      ((reduced G S T x y).induce (↑(insert x (rest S T x y)) : Set V)).edgeFinset.card + 9 := by
  have eq := d.potential_preserved h
  rw [potential_eq, potential_eq, d.size_reduction h] at eq
  omega

theorem degrees (cx : degIn G S x ≤ 5) (cy : degIn G S y ≤ 5) :
    degIn G S x = 5 ∧ degIn G S y = 5 ∧
    degIn G (rest S T x y) x = 2 ∧ degIn G (rest S T x y) y = 2 ∧
    degIn (reduced G S T x y) (insert x (rest S T x y)) x = 4 ∧
    ∀ v ∈ rest S T x y, degIn G S v = degIn (reduced G S T x y) (insert x (rest S T x y)) v := by
  classical
  have j := d.reverse_join h
  obtain ⟨dx,dy,_,_,ax,ay,_,_,dz⟩ :=
    j.critical_degrees ((d.ordered h).edge_critical h) (d.critical h) cx cy
  exact ⟨dx,dy,ax,ay,dz,fun _ hv => j.deg_split_interior hv⟩

theorem cap (cap : ∀ v ∈ S, degIn G S v ≤ 5) :
    ∀ v ∈ insert x (rest S T x y), degIn (reduced G S T x y) (insert x (rest S T x y)) v ≤ 5 := by
  classical
  exact ((d.reverse_join h).critical_caps ((d.ordered h).edge_critical h) (d.critical h) cap).2

end BK9.V3.LowTriangle
