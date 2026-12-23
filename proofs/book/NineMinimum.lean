import NineEscape

/-! # Minimize the number of Ore supports, then walk to a sink -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

variable {A B L U : Finset V} {a c : V} {F : SimpleGraph V} [DecidableRel F.Adj]

open Relation LowTriangle
variable {t u' : Sides V}

noncomputable def ores (G : SimpleGraph V) (X : Finset V) : Finset (Finset V) := by
  classical
  exact univ.filter fun W => ∃ (J : SimpleGraph V) (_ : DecidableRel J.Adj),
    Witness G X J W ∧ FiveOreOn J W

omit [DecidableRel G.Adj] in
theorem mem_ores : W ∈ ores G X ↔ ∃ (J : SimpleGraph V) (_ : DecidableRel J.Adj),
    Witness G X J W ∧ FiveOreOn J W := by
  classical
  simp [ores]

def Quiet (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V)
    (J : SimpleGraph V) [DecidableRel J.Adj] (W : Finset V) :=
  Witness G X J W ∧ W.card = 9 ∧ HasTerminal J W ∧ slack G X J W = ∅

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
include m sel

/-- A normal move cannot create a quiet nine. The entrant has an
adjacent release, and releases on the old vertices persist. -/
theorem quiet_back (path : ReflTransGen (P.Move G r K b) s t)
    (q : Quiet G (t b) J W) : Quiet G (s b) J W := by
  classical
  induction path with
  | refl => exact q
  | @tail a c path e ih =>
    apply ih
    obtain ⟨F,dec,U,x,w,d,rfl,next⟩ := e
    obtain ⟨j,nine,term,none⟩ := q
    obtain ⟨v,rv,xv⟩ := d.mate
    have stay := d.persists m sel next rv xv.ne.symm
    have edge := (d.meets m sel rv xv.ne.symm).mp xv
    have out : w ∉ W := fun ww =>
      (quiet_contacts m next j nine term none ww stay.1 edge).1 (d.enters m next).1 stay
    have old {z} (zw : z ∈ W) : z ∈ (a b).erase x := by
      have := j.sub zw
      simpa [exchange,show z ≠ w from fun e => out (e ▸ zw)] using this
    refine ⟨⟨fun _ k => mem_of_mem_erase (old k),j.edges,j.critical⟩,nine,term,?_⟩
    apply eq_empty_of_forall_notMem
    intro z h
    obtain ⟨lo,rz⟩ := mem_filter.mp h
    exact notMem_empty z (none.le (mem_filter.mpr ⟨lo,d.persists m sel next rz
      (mem_erase.mp (old (mem_filter.mp lo).1)).1⟩))

/-- Optimize over both kinds of step. Only the steps justified by an
actual high are needed to carry the opposite colouring. -/
def Allowed (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) (b : Bool) (s t : Sides V) :=
  Step G b s t ∧ (P.chosen G r).current K t

def Fewest (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) (b : Bool) (s : Sides V) :=
  (P.chosen G r).current K s ∧ ∀ t, ReflTransGen (P.Allowed G r K b) s t →
    (ores G (s b)).card ≤ (ores G (t b)).card

omit m sel in
theorem reach_current (cur : (P.chosen G r).current K s)
    (path : ReflTransGen (P.Allowed G r K b) s t) : (P.chosen G r).current K t := by
  rcases path.cases_tail with e | ⟨_,_,last⟩
  · exact e ▸ cur
  exact last.2

omit m sel in
theorem fewest_exists (b : Bool) (cur : (P.chosen G r).current K s) :
    ∃ t, ReflTransGen (P.Allowed G r K b) s t ∧ P.Fewest G r K b t := by
  classical
  let path := ReflTransGen (P.Allowed G r K b)
  obtain ⟨t,h,le⟩ := exists_min_image (univ.filter (path s)) (fun v => (ores G (v b)).card)
    ⟨s,mem_filter.mpr ⟨mem_univ _,.refl⟩⟩
  have p := (mem_filter.mp h).2
  exact ⟨t,p,reach_current cur p,fun v q => le v (mem_filter.mpr ⟨mem_univ _,p.trans q⟩)⟩

omit m sel in
theorem move_allowed (path : ReflTransGen (P.Move G r K b) s t) :
    ReflTransGen (P.Allowed G r K b) s t := by
  induction path with
  | refl => exact .refl
  | tail _ e ih =>
    have step := Move.legal e
    obtain ⟨_,_,_,_,_,_,_,next⟩ := e
    exact ih.tail ⟨step,next⟩

theorem sink_pool (cur : (P.chosen G r).current K s) (path : ReflTransGen (P.Move G r K b) s t)
    (sink : Sink (P.Move G r K b) t) (mem : W ∈ ores G (t b)) :
    ∃ (J : SimpleGraph V) (_ : DecidableRel J.Adj), Quiet G (s b) J W ∧ FiveOreOn J W := by
  obtain ⟨F,dec,f,ore⟩ := mem_ores.mp mem
  have ct := reach_current cur (move_allowed path)
  exact ⟨F,dec,quiet_back m sel path ⟨f,ore_nine m sel ct sink f ore⟩,ore⟩

theorem pool_quiet (few : P.Fewest G r K b s) (mem : W ∈ ores G (s b)) :
    ∃ (J : SimpleGraph V) (_ : DecidableRel J.Adj), Quiet G (s b) J W ∧ FiveOreOn J W := by
  classical
  obtain ⟨t,path,sink⟩ := terminal_exists (P.Move G r K b) s
  have sub : ores G (t b) ⊆ ores G (s b) := by
    intro U hu
    obtain ⟨F,dec,f,ore⟩ := sink_pool m sel few.1 path sink hu
    exact mem_ores.mpr ⟨F,dec,f.1,ore⟩
  exact sink_pool m sel few.1 path sink ((eq_of_subset_of_card_le sub
    (few.2 _ (move_allowed path))).ge mem)

#print axioms pool_quiet
end ThreeEdges.Support.Policy
