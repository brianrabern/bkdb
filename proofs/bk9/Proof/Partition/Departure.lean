import Partition.ExactMoves

/-! # A353 v2 VI §3. Eligible departures and their opposite activations -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {i x y : V} {p q r : Position V} {R : Finset V}

/-- An eligible nonlarge row with deletion decrease five. H initiates. -/
structure Departure (G : SimpleGraph V) [DecidableRel G.Adj] (q : Position V) (x : V) : Prop where
  own : x ∈ q.H
  small : ¬ Large G x
  off : Off q.right x
  saves : cost G q.H = cost G (q.H.erase x) + 5

def Position.vacate (q : Position V) (x : V) := {q with H := q.H.erase x}

def Position.substitute (q : Position V) (x y : V) :=
  {q with B := (insert x q.B).erase y,H := insert y (q.H.erase x),left := revise q.left x y}

theorem Departure.delete (d : Departure G q x) (m : Reverse.Minimum G) (b : Best G p q) :
    Restricted G p q (q.vacate x) := by
  obtain ⟨r,step,left,right⟩ := b.flip.delete m d.own d.small d.off d.saves
  have move : Move G q.flip (q.vacate x).flip :=
    (Local.deletion (p := q.flip) x d.own d.small d.off d.saves).move m (b.stable m).flip
  simpa using (step.replace move left right).flip

theorem Departure.activation (d : Departure G q x) (m : Reverse.Minimum G) (b : Best G p q) :
    ∃ i, Ordinary G (q.vacate x) i x (anchors G q.B x) := by
  have g := b.stable m
  have hit := (g.primary.flip.opposite (m.degree_le _) d.own d.saves).2.1
  have step := d.delete m b
  have hole : Hole (q.vacate x).B (q.vacate x).H x :=
    ⟨disjoint_right.mp g.primary.disj d.own,notMem_erase _ _⟩
  obtain ⟨i,R,a⟩ := (step.target.stable m).toReady.ordinary_four m hole hit.card_eq
  exact ⟨i,by change Ordinary G _ _ _ (anchors G (q.vacate x).B x)
              rw [a.contacts m step.target]; exact a⟩

theorem Departure.option (d : Departure G q x) (m : Reverse.Minimum G) (b : Best G p q) :
    OptionAt G p q x := by
  obtain ⟨i,a⟩ := d.activation m b
  exact ⟨_,.single (d.delete m b),i,_,a⟩

theorem Departure.one (d : Departure G q x) (m : Reverse.Minimum G) (c : Chosen G p q) :
    1 ≤ (anchors G q.B x ∩ options G p q).card := by
  obtain ⟨i,a⟩ := d.activation m c.toBest
  have up : ReflTransGen (Restricted G p) q (q.vacate x) := .single (d.delete m c.toBest)
  rw [c.options_eq up]
  exact a.one m (c.reached up)

theorem Departure.two (d : Departure G q x) (m : Reverse.Minimum G) (c : Chosen G p q)
    (allow : ∀ i z, q.left i = some (anchors G q.B x,z) → (actual G p i).card = 6 →
      ∀ y ∈ anchors G q.B x, Permitted G (insert x (anchors G q.B x)) y) :
    2 ≤ (anchors G q.B x ∩ options G p q).card := by
  obtain ⟨i,a⟩ := d.activation m c.toBest
  have up : ReflTransGen (Restricted G p) q (q.vacate x) := .single (d.delete m c.toBest)
  obtain ⟨z,lab⟩ := a.label
  rw [c.options_eq up]
  exact a.two m (c.reached up) (allow i z lab)

end BK9.V3.Partition
