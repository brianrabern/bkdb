import HistoriesDeclaration
import Partition.SingleSquare

/-! A353 v2 VII. Narrow histories and their projection to concrete wide walks. -/

namespace BK9.V3.Histories
open Finset BK9.V3.Partition

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q r s t p : Position V} {l k : Trace V}
  {x a u v : V} {D E : Finset V}

theorem squares (m : Reverse.Minimum G) (p : Position V) :
    Squares G (Wide G p) (opposite (Wide G p.flip)) :=
  fun _ _ _ _ _ _ _ h j => h.square j m

theorem rectangle (m : Reverse.Minimum G) (h : Walk (Wide G p) q l r)
    (j : Walk (Wide G p.flip) q.flip k s) :
    Apart G l k ∧ ∃ z, Walk (Wide G p) s.flip l z ∧ Walk (Wide G p.flip) r.flip k z.flip := by
  have other : Walk (opposite (Wide G p.flip)) q k s.flip := by simpa using j.flip
  obtain ⟨away,z,first,second⟩ := (squares m p).rectangle h other
  exact ⟨away,z,first,second.unflip⟩

/-- State invariant for the chosen orientation, with the first reference p fixed. -/
structure Stage (G : SimpleGraph V) [DecidableRel G.Adj] (p q : Position V)
    (D : Finset V) : Prop extends Held G q D where
  tied : Tied G p q
  small : ∀ d ∈ D, ¬ Large G d

/-- These fields are consequences of the tests for initiating a step.
They need only hold on the original history. -/
structure Begin (G : SimpleGraph V) [DecidableRel G.Adj] (p : Position V)
    (D : Finset V) (q : Position V) (x a : V) (r : Position V) : Prop where
  step : Wide G p q x a r
  out : x ∉ D
  miss : ∀ d ∈ D, ¬ G.Adj x d

theorem Stage.start (t : Tied G p q) : Stage G p q ∅ :=
  ⟨⟨empty_subset _,by simp,by simp⟩,t,by simp⟩

theorem Stage.next (h : Stage G p q D) (m : Reverse.Minimum G)
    (act : Begin G p D q x a r) : Stage G p r D := by
  have e := wide m p act.step
  have sub : D ⊆ q.H.erase x :=
    fun d hd => mem_erase.mpr ⟨fun eq => act.out (eq ▸ hd),h.sub hd⟩
  refine ⟨⟨?_,?_,?_⟩,act.step.target m,h.small⟩
  · rw [e.send]; exact sub.trans (subset_insert _ _)
  · intro d hd
    have eq : anchors G (q.H.erase x) d = anchors G q.H d := by
      rw [anchors,filter_erase]
      exact erase_eq_of_notMem (fun hit => act.miss _ hd (mem_filter.mp hit).2.symm)
    rw [e.send]
    apply le_trans _ (degIn_mono (subset_insert a (q.H.erase x)) d)
    rw [degIn,eq]; exact h.degree _ hd
  intro d hd
  have da : d ≠ a := fun eq => disjoint_right.mp e.primary.disj e.mem (eq ▸ h.sub hd)
  rw [e.right]
  exact (off_revise da (mem_erase.mp (sub hd)).1).mpr (h.off _ hd)

omit [Fintype V] [DecidableRel G.Adj] in
theorem nonLarge_insert (small : ∀ d ∈ D, ¬ Large G d) (s : ¬ Large G v) :
    ∀ d ∈ insert v D, ¬ Large G d := by
  intro d hd
  rcases mem_insert.mp hd with rfl|h
  · exact s
  exact small _ h

theorem Stage.add (h : Stage G p q D) (d : Declare G (Wide G p) q D v) :
    Stage G p q (insert v D) := ⟨d.held h.toHeld,h.tied,nonLarge_insert h.small d.small⟩

/-- The two rules can use any concrete tests, including fixed-D indexed
terminal components. Their two soundness proofs are deliberately explicit. -/
structure Rules (G : SimpleGraph V) [DecidableRel G.Adj] (p : Position V) where
  initiate : Finset V → Step V
  declare : Finset V → Position V → V → Prop
  step : ∀ ⦃D q x a r⦄, Stage G p q D → initiate D q x a r → Begin G p D q x a r
  mark : ∀ ⦃D q v⦄, Stage G p q D → declare D q v → Declare G (Wide G p) q D v

inductive History (A : Rules G p) (q : Position V) :
    Trace V → Position V → Finset V → Prop
  | start : History A q [] q ∅
  | step {l : Trace V} {r s : Position V} {D : Finset V} {x a : V} :
    History A q l r D → A.initiate D r x a s → History A q (l ++ [(x,a)]) s D
  | mark {l : Trace V} {r : Position V} {D : Finset V} {v : V} :
    History A q l r D → A.declare D r v → History A q l r (insert v D)

namespace History
variable {A : Rules G p} {B : Rules G p.flip} (m : Reverse.Minimum G) (start : Tied G p q)

theorem stage (h : History A q l r D) (m : Reverse.Minimum G) (t : Tied G p q) :
    Stage G p r D := by
  induction h with
  | start => exact Stage.start t
  | step _ act ih => exact ih.next m (A.step ih act)
  | mark _ add ih => exact ih.add (A.mark ih add)

include m start
theorem walk (h : History A q l r D) : Walk (Wide G p) q l r := by
  induction h with
  | start => exact .nil _
  | step h act ih => exact ih.append (.single (A.step (h.stage m start) act).step)
  | mark _ _ ih => exact ih

theorem commute (h : History A q l r D) (j : History B q.flip k s E) :
    Apart G l k ∧ ∃ z, Walk (Wide G p) s.flip l z ∧ Walk (Wide G p.flip) r.flip k z.flip :=
  rectangle m (h.walk m start) (j.walk m start.flip)

end History
end BK9.V3.Histories
