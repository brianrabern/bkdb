import Partition.Balance

/-! # A353 v2 VI §2. The restricted recurrent class Y -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {i x y : V} {p q r s : Position V} {R : Finset V}

/-- The induced directed graph on the maxima with the same covered indices. -/
structure Restricted (G : SimpleGraph V) [DecidableRel G.Adj] (p q r : Position V) : Prop where
  move : Move G q r
  source : Best G p q
  target : Best G p r

theorem Restricted.flip (a : Restricted G p q r) : Restricted G p.flip q.flip r.flip :=
  ⟨a.move.flip,a.source.flip,a.target.flip⟩

theorem restricted_flip (a : ReflTransGen (Restricted G p) q r) :
    ReflTransGen (Restricted G p.flip) q.flip r.flip := by
  induction a with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail step.flip

structure Chosen (G : SimpleGraph V) [DecidableRel G.Adj] (p q : Position V) : Prop
    extends Best G p q where
  terminal : Terminal (Restricted G p) q

theorem chosen_exists (m : Reverse.Minimum G) : ∃ p q, Chosen G p q := by
  obtain ⟨p,q,b⟩ := best_exists m
  obtain ⟨r,walk,t⟩ := terminal_exists (Restricted G p) q
  refine ⟨p,r,?_,t⟩
  cases walk with
  | refl => exact b
  | tail _ step => exact step.target

theorem Chosen.flip (c : Chosen G p q) : Chosen G p.flip q.flip := by
  refine ⟨c.toBest.flip,?_⟩
  intro r walk
  have back : ReflTransGen (Restricted G p) q r.flip := by simpa using restricted_flip walk
  simpa using restricted_flip (c.terminal r.flip back)

theorem Chosen.reached (c : Chosen G p q) (walk : ReflTransGen (Restricted G p) q r) :
    Chosen G p r := by
  refine ⟨?_,fun _ path => (c.terminal _ (walk.trans path)).trans walk⟩
  cases walk with
  | refl => exact c.toBest
  | tail _ step => exact step.target

theorem Local.realize (a : Local G q s) (m : Reverse.Minimum G) (g : Good G q) :
    ∃ r, Move G q r ∧ r.B = s.B ∧ r.H = s.H ∧ Register G s r := by
  obtain ⟨r,reg⟩ := (a.good m g).register m
  exact ⟨r,.inl ⟨s,.inl a,reg⟩,reg.1.symm,reg.2.1.symm,reg⟩

theorem Best.delete (b : Best G p q) (m : Reverse.Minimum G)
    (own : y ∈ q.B) (small : ¬ Large G y) (off : Off q.left y)
    (eq : cost G q.B = cost G (q.B.erase y) + 5) :
    ∃ r, Restricted G p q r ∧ r.B = q.B.erase y ∧ r.H = q.H := by
  obtain ⟨r,step,left,right,_⟩ := (Local.deletion y own small off eq).realize m (b.stable m).toGood
  refine ⟨r,⟨step,b,b.unchanged step ?_ ?_⟩,left,right⟩
  · rw [left]; exact b.erase m own off
  rw [right]; exact Preserves.same _ _ _

theorem Ordinary.fill_other (a : Ordinary G q i x R) (m : Reverse.Minimum G) (b : Best G p q)
    (ok : Free G (insert x q.H)) :
    ∃ r, Restricted G p q r ∧ r.B = q.B ∧ r.H = insert x q.H := by
  obtain ⟨s,step,left,right,_⟩ := (Local.fill x a.hole.flip ok).realize m (b.stable m).flip.toGood
  have move : Restricted G p.flip q.flip s := by
    refine ⟨step,b.flip,b.flip.unchanged step ?_ ?_⟩
    · rw [left]; exact preserves_insert _ (a.no_opposite m b)
    rw [right]; exact Preserves.same _ _ _
  exact ⟨s.flip,by simpa using move.flip,right,left⟩

theorem Ordinary.repair (a : Ordinary G q i x R) (m : Reverse.Minimum G) (b : Best G p q)
    (c : Repair G q.flip x y) :
    ∃ r, Restricted G p q r ∧ r.B = q.B ∧ r.H = (insert x q.H).erase y := by
  obtain ⟨s,step,left,right,_⟩ := c.move m (b.stable m).flip.toGood
  have move : Restricted G p.flip q.flip s := by
    refine ⟨step,b.flip,b.flip.unchanged step ?_ ?_⟩
    · rw [left]; exact a.repair_score m b c
    rw [right]; exact Preserves.same _ _ _
  exact ⟨s.flip,by simpa using move.flip,right,left⟩

end BK9.V3.Partition
