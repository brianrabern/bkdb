import Partition.SingleSquare

/-! # A353 v2 VII §1. The fixed-declaration initiation rules -/

namespace BK9.V3.Partition
open Finset GallaiForest

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {x y : V} {p q r : Position V} {D W : Finset V}

structure Declared (G : SimpleGraph V) (q : Position V) (D : Finset V) : Prop where
  sub : D ⊆ q.H
  small : ∀ v ∈ D, ¬ Large G v
  off : ∀ v ∈ D, Off q.right v

def CountedFour (G : SimpleGraph V) (B P : Finset V) : Prop :=
  ∃ C ∈ counted G B, P ⊆ C

def Selective (G : SimpleGraph V) [DecidableRel G.Adj] (q : Position V)
    (x : V) (R : Finset V) : Prop :=
  CountedFour G q.B (anchors G q.B x) ∨
    ∀ z ∈ anchors G q.H x, z ∉ R → Large G z ∨ ¬ Off q.right z ∨
      ∃ P ⊆ q.B, G.IsNClique 4 P ∧ Completes G P z

/-- The edge xw lies on a cycle in S exactly when w links off x to
another neighbour of x. The first clause includes the edge itself. -/
def Cyclic (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x w : V) : Prop :=
  x ∈ S ∧ w ∈ anchors G S x ∧ ∃ u ∈ anchors G S x, u ≠ w ∧ Reach G (S.erase x) w u

/-- The additional tests use either all choices or the actual specified
entrant in the cyclic case. -/
inductive Additional (G : SimpleGraph V) [DecidableRel G.Adj] (J : SimpleGraph V)
    [DecidableRel J.Adj] (q : Position V) (D W : Finset V) (x y : V) : Prop
  | first (inside : anchors G q.H x ⊆ W)
  | second (w : V) (four : degIn J W x = 4)
      (all : anchors G q.H x = insert w (anchors J W x))
      (full : Completes G (anchors G q.B x) w) (links : 2 ≤ degIn G (W.erase x) w)
  | third (w : V) (four : degIn J W x = 4)
      (all : anchors G q.H x = insert w (anchors J W x))
      (full : Completes G (anchors G q.B x) w) (cyclic : Cyclic G (q.H \ D) x w)
      (other : 1 ≤ degIn G (W.erase x) y)

def ExtraPlace (G : SimpleGraph V) [DecidableRel G.Adj] (p q : Position V) (x y : V) : Prop :=
  (∃ X, CompleteClass G X ∧ X.card = 7 ∧ x ∈ X) ∨
    (¬ Large G x ∧ Off q.right x ∧ CountedFour G q.B (anchors G q.B x) ∧
      2 ≤ (anchors G q.B x ∩ options G p q).card ∧ OptionAt G p q y)

inductive Rule (G : SimpleGraph V) [DecidableRel G.Adj] (J : SimpleGraph V)
    [DecidableRel J.Adj] (p q : Position V) (D W : Finset V) (x y : V) : Prop
  | high (hi : 5 ≤ degIn J W x) (off : Off q.right x)
      (choice : Large G x ∨ OptionAt G p q y) (hit : y ∈ anchors G q.B x)
  | omitted {X : Finset V} {z : V} (c : CompleteClass G X)
      (xx : x ∈ X) (zx : z ∈ X) (zw : z ∈ W) (diff : x ≠ z) (miss : ¬ J.Adj x z)
      (hit : y ∈ anchors G q.B x)
  | single {i z : V} {R : Finset V} (hi : 5 ≤ degIn J W x)
      (lab : q.right i = some (R,z)) (xr : x ∈ R) (only : Sole G R y)
      (one : Sole G (anchors G q.B x) x) (select : Selective G q x R)
  | double {i z u : V} {R : Finset V} (hi : 5 ≤ degIn J W x)
      (lab : q.right i = some (R,z)) (xr : x ∈ R)
      (pair : Double G (anchors G q.B x) R y x u)
  | additional (saves : cost G q.H = cost G (q.H.erase x) + 5)
      (clean : anchors G q.H x ⊆ q.H \ D) (place : ExtraPlace G p q x y)
      (hit : y ∈ anchors G q.B x) (test : Additional G J q D W x y)

structure Initiate (G : SimpleGraph V) [DecidableRel G.Adj] (p : Position V)
    (D : Finset V) (q : Position V) (x y : V) (r : Position V) : Prop where
  source : Tied G p q
  declared : Declared G q D
  test : ∃ (J : SimpleGraph V) (W : Finset V), Witness G (q.H \ D) J W ∧ x ∈ W ∧
    ∃ _d : DecidableRel J.Adj, Rule G J p q D W x y
  target_eq : r = q.turn x y

omit [Fintype V] [DecidableRel G.Adj] [DecidableRel J.Adj] in
theorem Witness.enlarge {A B : Finset V} (w : Witness G A J W) (sub : A ⊆ B) :
    Witness G B J W := ⟨w.sub.trans sub,w.edges,w.critical⟩

end BK9.V3.Partition
