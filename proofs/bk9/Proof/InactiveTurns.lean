import InactiveWitness

/-! XII §4 to XIII §1. Restrict exchanges at moving highs to entrants from
the joint reference B. The right book, and the H positions outside that
reference side, stay fixed. The witness can change at every turn. -/
namespace BK9.V3.Partition
open Finset Static HighLabels
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D U Q R : Finset V}
  {T : V → Finset V} {x y z u v a b i : V} {p q : Position V}

open Relation
variable {l k n : Lift V}

/-- An ordinary reference option, or a reference position on the opposite
four at a large moving high, may enter H in this restriction. -/
inductive MovingTurn (G : SimpleGraph V) [DecidableRel G.Adj] (p : Position V)
    (D : Finset V) (l k : Lift V) : Lift V → Prop where
  | move {J : SimpleGraph V} [DecidableRel J.Adj] {W : Finset V} {x y : V}
      (w : Witness G (k.state.H \ D) J W) (hx : x ∈ movingHighs k.state J W)
      (old : y ∈ l.state.B) (hit : y ∈ anchors G k.state.B x)
      (ok : Large G x ∨ OptionAt G p k.state y) :
      MovingTurn G p D l k (k.advance x y (k.state.turn x y))

namespace Joint
variable (j : Joint G p D l k) (m : Reverse.Minimum G)
include j m

/-- For every legal exchange with entrant on reference B, the departure
is also on reference B, and the resulting state is another joint maximum. -/
theorem reference_turn (a : Initiate G p D k.state x y q) (old : y ∈ l.state.B) :
    Joint G p D l (k.advance x y q) ∧ q.H \ l.state.B = k.state.H \ l.state.B := by
  have orig := j.specified m a old
  have w := a.wide m
  have e := w.effect m
  have out : y ∉ k.state.H :=
    disjoint_left.mp (a.source.stable m).primary.disj (mem_anchors.mp e.hit).1
  let F := k.state.H.erase x ∩ l.state.B
  have size : (q.H ∩ l.state.B).card = (k.state.H ∩ l.state.B).card := by
    have h : insert x F = k.state.H ∩ l.state.B := by
      rw [show F = k.state.H.erase x ∩ l.state.B from rfl,
        ← insert_inter_of_mem orig,insert_erase e.own]
    rw [w.right,insert_inter_of_mem old]
    change (insert y F).card = _
    rw [← h,card_insert_of_notMem (fun i => out (mem_erase.mp (mem_inter.mp i).1).2),
      card_insert_of_notMem (fun i => notMem_erase _ _ (mem_inter.mp i).1)]
  refine ⟨⟨j.all,j.path.tail a.advance,fun n h => ?_⟩,?_⟩
  · change _ ≤ (q.H ∩ l.state.B).card
    rw [size]
    exact j.best n h
  rw [w.right]
  ext u
  by_cases b : u ∈ l.state.B
  · simp [b]
  have ux : u ≠ x := fun eq => b (eq ▸ orig)
  have uy : u ≠ y := fun eq => b (eq ▸ old)
  simp [ux,uy]

theorem moving_turn (step : MovingTurn G p D l k n) :
    Joint G p D l n ∧ n.state.right = k.state.right ∧
      n.state.H \ l.state.B = k.state.H \ l.state.B := by
  cases step with
  | @move J _ W x y w hx old hit ok =>
    obtain ⟨hi,off⟩ := off_high_iff.mp (mem_movingHighs.mp hx)
    have a : Initiate G p D k.state x y (k.state.turn x y) :=
      ⟨j.stage.tied,j.stage.declared,⟨J,W,w,hi.1,_,.high hi.2.ge off ok hit⟩,rfl⟩
    obtain ⟨j',eq⟩ := j.reference_turn m a old
    exact ⟨j',((a.wide m).book_right).trans (off.unchanged _),eq⟩

theorem moving_walk (path : ReflTransGen (MovingTurn G p D l) k n) :
    Joint G p D l n ∧ n.state.right = k.state.right ∧
      n.state.H \ l.state.B = k.state.H \ l.state.B := by
  induction path with
  | refl => exact ⟨j,rfl,rfl⟩
  | tail _ step ih =>
    obtain ⟨next,book,side⟩ := ih.1.moving_turn m step
    exact ⟨next,book.trans ih.2.1,side.trans ih.2.2⟩

end Joint
end BK9.V3.Partition
