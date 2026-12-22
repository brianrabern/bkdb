import ThreeTipsFamily
import Partition.FixedD

/-! A353 v2 VII §1, VIII §§1,4. Identify type U in a given witness.
Separate the local eligibility tests from the joint-reference estimates. -/

namespace BK9.V3.Partition
open Finset Inactive Static

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D U Q R : Finset V}
  {T : V → Finset V} {x y z u v a b i : V} {p q : Position V}

/-- VII §1 case 1 with an uncounted opposite component, regardless
of whether the selective test succeeds. -/
def UncountedPair (G : SimpleGraph V) [DecidableRel G.Adj] (q : Position V) (x : V) : Prop :=
  ∃ i R z w, q.right i = some (R,z) ∧ x ∈ R ∧ Sole G R w ∧
    Sole G (anchors G q.B x) x ∧ ¬ CountedFour G q.B (anchors G q.B x)

noncomputable def typeURows (G J : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel J.Adj]
    (q : Position V) (W : Finset V) : Finset V := by
  classical
  exact (highs J W).filter (UncountedPair G q)


omit [Fintype V] in
@[simp] theorem mem_typeURows :
    x ∈ typeURows G J q W ↔ x ∈ highs J W ∧ UncountedPair G q x := by
  classical
  simp [typeURows]

theorem Witness.typeU_groups (w : Witness G (q.H \ D) J W) (m : Reverse.Minimum G)
    (t : Tied G p q) (decl : Declared G q D) :
    ∃ T, WitnessGroups G J p q D W (typeURows G J q W) T := by
  classical
  have info (x) (hx : x ∈ typeURows G J q W) :
      ∃ R, x ∈ R ∧ ∃ i z, q.right i = some (R,z) := by
    obtain ⟨i,R,z,_,lab,xr,_⟩ := (mem_typeURows.mp hx).2
    exact ⟨R,xr,i,z,lab⟩
  choose! R mem label using info
  refine ⟨fun x => (R x).erase x,m,t,decl,w,fun _ h => (mem_typeURows.mp h).1,?_,?_⟩
  · intro x hx
    obtain ⟨i,z,lab⟩ := label x hx
    exact ⟨notMem_erase _ _,i,z,by rw [four,insert_erase (mem x hx)];exact lab⟩
  intro x hx
  obtain ⟨_,_,_,_,_,_,_,only,_⟩ := (mem_typeURows.mp hx).2
  exact only

/-- Initiations with enough choices for the maximum argument of VIII §1.
A sole completion is sufficient even at a selective exchange. -/
inductive GroupStart (G : SimpleGraph V) [DecidableRel G.Adj] (p q : Position V)
    (D : Finset V) (x : V) : Prop
  | single (one : Sole G (anchors G q.B x) x) (y : V) (step : Initiate G p D q x y (q.turn x y))
  | ordinary (small : ¬ Large G x) (a b : V) (diff : a ≠ b)
      (first : Initiate G p D q x a (q.turn x a)) (second : Initiate G p D q x b (q.turn x b))
  | large (big : Large G x) (size : (anchors G q.B x).card = 4)
      (all : ∀ y ∈ anchors G q.B x, Initiate G p D q x y (q.turn x y))

theorem GroupStart.effect (st : GroupStart G p q D x) (m : Reverse.Minimum G) :
    ∃ y, SwapEffect G q.H q.B x y := by
  cases st with
  | single _ y step => exact ⟨_,(step.wide m).effect m⟩
  | ordinary _ a b _ first _ => exact ⟨_,(first.wide m).effect m⟩
  | large _ size all =>
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (anchors G q.B x).card by omega)
    exact ⟨_,((all y hy).wide m).effect m⟩

/-- Only this separation of starters uses joint-reference maximality. -/
def StartSeparation (G : SimpleGraph V) [DecidableRel G.Adj] (p q : Position V)
    (D : Finset V) : Prop :=
  ∀ x y, GroupStart G p q D x → GroupStart G p q D y → G.Adj x y →
    anchors G q.B x = anchors G q.B y

namespace WitnessGroups
variable (s : WitnessGroups G J p q D W U T)
include s

theorem off_start (hx : x ∈ highs J W) (off : Off q.right x) : GroupStart G p q D x := by
  obtain ⟨hw,hi⟩ := mem_filter.mp hx
  have high := s.high hx
  have h := s.stable.primary.flip
  have step (y) (hy : y ∈ anchors G q.B x) (ok : Large G x ∨ OptionAt G p q y) :
      Initiate G p D q x y (q.turn x y) :=
    ⟨s.tied,s.declared,⟨J,W,s.witness,hw,_,.high hi.ge off ok hy⟩,rfl⟩
  by_cases big : Large G x
  · exact .large big (high.four s.min h).card_eq (fun _ hy => step _ hy (.inl big))
  have dep : Departure G q x := ⟨high.mem,big,off,high.saves s.min h⟩
  obtain ⟨a,ha,b,hb,diff⟩ := one_lt_card.mp (dep.high_two s.min s.tied high)
  exact .ordinary big a b diff
    (step a (mem_inter.mp ha).1 (.inr (mem_options.mp (mem_inter.mp ha).2)))
    (step b (mem_inter.mp hb).1 (.inr (mem_options.mp (mem_inter.mp hb).2)))

theorem start_or_twin (hx : x ∈ highs J W) (notU : ¬ UncountedPair G q x) :
    GroupStart G p q D x ∨ ∃ w ∈ anchors G q.B x, Twins G x w := by
  by_cases off : Off q.right x
  · exact .inl (s.off_start hx off)
  unfold Off at off
  push Not at off
  obtain ⟨i,R,z,lab,xr⟩ := off
  obtain ⟨hw,hi⟩ := mem_filter.mp hx
  have c : Protected G q.flip i x R := ⟨s.tied.filled.flip,s.high hx,⟨z,lab⟩,xr⟩
  have recd := s.stable.right.label _ _ _ lab
  have pair := c.paired s.min s.stable.flip.toGood recd.record
  cases c.classify s.min s.stable.flip.toGood recd.record with
  | transfer v d vr => exact (s.stable.flip.no_transfer s.min c d vr).elim
  | paired only one =>
    have count : CountedFour G q.B (anchors G q.B x) :=
      by_contra fun no => notU ⟨i,R,z,z,lab,xr,only,one,no⟩
    exact .inl (.single one z ⟨s.tied,s.declared,
      ⟨J,W,s.witness,hw,_,.single hi.ge lab xr only one (.inl count)⟩,rfl⟩)
  | two v d _ =>
    have one : Sole G (anchors G q.B x) x := ⟨pair.xp,fun _ hit => d.unique_left s.min hit⟩
    exact .inl (.single one z ⟨s.tied,s.declared,
      ⟨J,W,s.witness,hw,_,.double hi.ge lab xr d⟩,rfl⟩)
  | edge _ _ _ twins => exact .inr ⟨z,pair.wp,twins⟩

theorem twin_same (hx : x ∈ highs J W) (twin : ∃ w ∈ anchors G q.B x, Twins G x w)
    (own : y ∈ q.H) (save : cost G q.H = cost G (q.H.erase y) + 5)
    (e : G.Adj x y) : anchors G q.B x = anchors G q.B y := by
  obtain ⟨w,hw,tw⟩ := twin
  have h := s.stable.primary.flip
  have ne : y ≠ w := fun eq => disjoint_left.mp h.disj own (eq.symm ▸ (mem_anchors.mp hw).1)
  exact h.opp_coincide s.min.degree_le own save (filter_subset ..) ((s.high hx).four s.min h)
    hw ((tw.2 y e.ne.symm ne).mp e).symm

end WitnessGroups
end BK9.V3.Partition
