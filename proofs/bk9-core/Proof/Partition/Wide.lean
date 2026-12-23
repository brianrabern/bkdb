import Partition.CompleteClass

/-! # A353 v2 VII §§1–2. The wider relation used for transporting exchanges -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {x y i : V} {X R : Finset V} {p q r s : Position V}

/-- H is always the initiating side. The corresponding B move uses flip. -/
def Position.turn (q : Position V) (x y : V) : Position V :=
  (q.flip.exchange x y).flip

omit [Fintype V] in
theorem Position.turn_eq (q : Position V) (x y : V) :
    q.turn x y = {q with
      B := (insert x q.B).erase y, H := insert y (q.H.erase x),
      left := revise q.left x y, right := revise q.right y x} := by
  simp [Position.turn,Position.exchange,Position.flip,image_image,Function.comp_def]

inductive Use (G : SimpleGraph V) [DecidableRel G.Adj] (p q : Position V) (x y : V) : Prop
  | ordinary (d : Departure G q x) (hit : y ∈ anchors G q.B x) (o : OptionAt G p q y)
  | large {X : Finset V} (c : CompleteClass G X) (xx : x ∈ X) (own : x ∈ q.H)
      (saves : cost G q.H = cost G (q.H.erase x) + 5) (hit : y ∈ anchors G q.B x)
  | paired {i : V} {R : Finset V} (a : Protected G q.flip i x R)
      (only : Sole G R y) (one : Sole G (anchors G q.B x) x)
  | two {i z : V} {R : Finset V} (c : CaseTwo G q.flip i x y z R)

structure Wide (G : SimpleGraph V) [DecidableRel G.Adj] (p q : Position V)
    (x y : V) (r : Position V) : Prop where
  source : Tied G p q
  use : Use G p q x y
  target_eq : r = q.turn x y

theorem Wide.deterministic (a : Wide G p q x y r) (b : Wide G p q x y s) : r = s :=
  a.target_eq.trans b.target_eq.symm

theorem Wide.left (a : Wide G p q x y r) : r.B = (insert x q.B).erase y := by
  rw [a.target_eq]; rfl

theorem Wide.right (a : Wide G p q x y r) : r.H = insert y (q.H.erase x) := by
  rw [a.target_eq]; rfl

theorem Wide.book_left (a : Wide G p q x y r) : r.left = revise q.left x y := by
  rw [a.target_eq]; rfl

theorem Wide.book_right (a : Wide G p q x y r) : r.right = revise q.right y x := by
  rw [a.target_eq]; rfl

theorem Protected.single_restricted (a : Protected G q i x R) (m : Reverse.Minimum G)
    (b : Best G p q) (only : Sole G R y) (one : Sole G (anchors G q.H x) x) :
    Restricted G p q (q.exchange x y) := by
  obtain ⟨_,_,lab,mark,_⟩ := (b.stable m).paired m a only one
  exact b.marked_exchange m a only one lab mark

theorem Wide.effect (a : Wide G p q x y r) (m : Reverse.Minimum G) :
    SwapEffect G q.H q.B x y := by
  have g := a.source.stable m
  cases a.use with
  | ordinary d hit o => exact (d.substitute m a.source.toChosen hit o).2
  | large c xx own saves hit => exact g.primary.flip.large_effect m own (c.large xx) saves hit
  | paired active only => exact active.effect m g.flip.toGood only.1
  | two c => exact c.active.effect m g.flip.toGood c.double.xp

theorem Wide.transport (a : Wide G p q x y r) (m : Reverse.Minimum G) :
    ReflTransGen (Restricted G p) q r ∧ Tied G p r := by
  have t := a.source
  rw [a.target_eq]
  cases a.use with
  | ordinary d hit o =>
    have eq : q.turn x y = q.substitute x y := by
      rw [Position.turn_eq,d.off.unchanged]; rfl
    rw [eq]
    exact ⟨(d.substitute m t.toChosen hit o).1,d.tied m t hit o⟩
  | large c xx own saves hit =>
    have g := t.stable m
    have lx := c.large xx
    have sub := g.primary.flip.large_inside m own lx saves c.piece xx
    have ly := c.large (sub hit)
    have eq : q.turn x y = q.largeSwap x y := by
      rw [Position.turn_eq,(lx.off m g.right).unchanged,(ly.off m g.left).unchanged]; rfl
    rw [eq]
    exact ⟨.single (t.toBest.large_exact m own lx saves hit),c.exchange m t xx own saves hit⟩
  | paired active only one =>
    have step := active.single_restricted m t.flip.toBest only one
    exact ⟨.single (by simpa [Position.turn] using step.flip),
      by simpa [Position.turn] using (active.tied m t.flip only.1 step).flip⟩
  | two c =>
    have step := c.restricted m t.flip.toBest
    exact ⟨.single (by simpa [Position.turn] using step.flip),
      by simpa [Position.turn] using (c.active.tied m t.flip c.double.xp step).flip⟩

theorem Wide.target (a : Wide G p q x y r) (m : Reverse.Minimum G) : Tied G p r :=
  (a.transport m).2

end BK9.V3.Partition
