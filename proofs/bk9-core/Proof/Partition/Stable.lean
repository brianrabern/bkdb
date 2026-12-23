import Partition.Marks

/-! # A353 v2 V §4. The fixed preliminary system and its immediate consequences -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {R Q : Finset V} {i j x w s y z a b : V} {p q : Position V}

structure Stable (G : SimpleGraph V) [DecidableRel G.Adj] (p : Position V) : Prop
    extends Ready G p where
  marked : Marked G p
  terminal : Terminal (Move G) p

theorem stable_exists (m : Reverse.Minimum G) :
    ∃ p q, Ready G p ∧ First G p.B p.H ∧ p.marks = ∅ ∧
      ReflTransGen (Move G) p q ∧ Stable G q := by
  obtain ⟨p,q,h,first,empty,walk,t,all⟩ := preliminary_class m
  have old : Marked G p := by simp [Marked,empty]
  exact ⟨p,q,h,first,empty,walk,all q .refl,walk_marked m walk h old,t⟩

theorem Stable.flip (g : Stable G p) : Stable G p.flip :=
  ⟨g.toReady.flip,fun i j mem => (g.marked j i ((p.marks_flip _).mp mem)).flip,g.terminal.flip⟩

theorem Stable.reached (g : Stable G p) (m : Reverse.Minimum G)
    (walk : ReflTransGen (Move G) p q) : Stable G q :=
  ⟨walk_ready m walk g.toReady,walk_marked m walk g.toReady g.marked,
    fun r path => (g.terminal r (walk.trans path)).trans walk⟩

theorem Stable.no_transfer (g : Stable G p) (m : Reverse.Minimum G)
    (c : Protected G p i x R) (d : Double G R (anchors G p.H x) x w s) : s ∉ R := by
  intro sr
  obtain ⟨j,F,reg,ex⟩ := c.can_transfer g.toGood d sr
  have erase : Erased G p (p.transfer i F) i := ⟨x,w,s,R,j,F,c,d,sr,reg,rfl⟩
  exact erase.no_return m g.toReady (g.terminal _ (.single (.inr (.inl (.inl ex)))))

theorem Stable.installed (g : Stable G p) (m : Reverse.Minimum G)
    {F : Book V} (reg : Install p.right Q x j F) (step : Move G p q)
    (same : q.right = F) : ∃ w, p.right j = some (Q,w) := by
  cases reg with
  | old u mem => exact ⟨_,mem⟩
  | fresh free _ =>
    have eq : q.right j = some (Q,x) := by rw [same,Function.update_self]
    obtain ⟨A,w,old,_⟩ := (g.terminal.fixed m g.toReady (.single step)).2.2.2 j _ _ eq
    rw [free] at old
    contradiction

theorem Stable.paired (g : Stable G p) (m : Reverse.Minimum G)
    (c : Protected G p i x R) (only : Sole G R w) (one : Sole G (anchors G p.H x) x) :
    ∃ j z, p.right j = some (anchors G p.H x,z) ∧ (i,j) ∈ p.marks ∧
      Move G p (p.exchange x w) := by
  obtain ⟨j,F,reg,ex⟩ := c.can_mark g.toGood only one
  have step : Move G p (p.pair i j F) := .inr (.inl (.inl ex))
  obtain ⟨z,lab⟩ := g.installed m reg step rfl
  have mark : (i,j) ∈ p.marks := by
    rw [g.terminal.marks (.single step)]
    exact mem_insert_self _ _
  exact ⟨j,z,lab,mark,.inr (.inl (.inl (.single c only one ⟨z,lab⟩ mark)))⟩

theorem Stable.no_shrink (g : Stable G p) (m : Reverse.Minimum G)
    (c : Candidate G p x a b) : ¬ (Off p.left a ∧ Off p.left b) := by
  rintro ⟨ha,hb⟩
  obtain ⟨j,F,reg,act⟩ := c.can_register g.toGood
  have first : Move G p {p with right := F} := .inr (.inl (.inr (.inr act)))
  obtain ⟨w,old⟩ := g.installed m reg first rfl
  obtain ⟨u,hu,shrink,less⟩ := c.can_shrink m old ha hb
  have step : Move G p (p.shrink (anchors G p.H x) x a b u j) :=
    .inr (.inl (.inr (.inr shrink)))
  obtain ⟨A,v,mem,eq⟩ := (g.terminal.fixed m g.toReady (.single step)).2.2.1 j _ _ old
  simp only [Position.shrink,Function.update_self,Option.some.injEq,Prod.mk.injEq] at mem
  obtain ⟨rfl,rfl⟩ := mem
  exact less.2 eq.ge

theorem Stable.left_installed (g : Stable G p) (m : Reverse.Minimum G)
    {F : Book V} (reg : Install p.left Q x i F) (step : Move G p q)
    (same : q.left = F) : ∃ w, p.left i = some (Q,w) :=
  g.flip.installed m reg step.flip same

theorem Stable.exit_label (g : Stable G p) (m : Reverse.Minimum G)
    (fill : Filled p.B p.H) (a : High G p.B x) (small : ¬ Large G x) (off : Off p.left x)
    (yp : y ∈ anchors G p.H x) (out : 0 < degIn G (p.H \ anchors G p.H x) y) :
    ∃ i z, p.left i = some (anchors G (p.B.erase x) y,z) := by
  obtain ⟨i,F,reg,act⟩ := a.can_register_exit g.toGood fill small off yp out
  have step : Move G p {p with left := F} := .inr (.inl (.inr (.inl act)))
  exact ⟨i,g.left_installed m reg step rfl⟩

theorem Stable.three_overlap (g : Stable G p) (m : Reverse.Minimum G)
    (fill : Filled p.B p.H) (label : Recorded G p.B Q x)
    (row : y ∈ p.B \ Q) (hits : 3 ≤ degIn G Q y) :
    ∃ i A z, p.left i = some (A,z) ∧ ¬ Disjoint A Q := by
  by_contra! dis
  obtain ⟨i,F,reg,act⟩ := label.can_register_three g.toGood fill row hits dis
  have step : Move G p {p with left := F} := .inr (.inl (.inr (.inl act)))
  obtain ⟨z,old⟩ := g.left_installed m reg step rfl
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < Q.card by rw [label.four.card_eq]; decide)
  exact disjoint_left.mp (dis _ _ _ old) hv hv

end BK9.V3.Partition
