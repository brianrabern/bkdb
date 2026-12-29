import NinePair
import CoreBalance

/-! # A counterexample forces a closed family of rotating nines -/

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

/-- At every state in the family, each support is quiet and either
tip can move. Every trial stays in the family, replacing one support. -/
def Rotates (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) (b : Bool) (A : Set (Sides V)) : Prop :=
  A.Nonempty ∧ ∀ s ∈ A, P.Fewest G r K b s ∧ (ores G (s b)).Nonempty ∧
    ∀ W ∈ ores G (s b), ∃ (J : SimpleGraph V) (_ : DecidableRel J.Adj),
      Quiet G (s b) J W ∧ FiveOreOn J W ∧
      ∀ T x y, LowTriangle J W T x y →
        (∃ R : Finset V, 2 ≤ R.card ∧ ∀ w ∈ R, P.Trial G r K s b x w) ∧
        (let Q := anchors G (s (!b)) x
         carrier G Q = insert x Q ∧ G.IsNClique 5 (insert x Q) ∧
           ∀ v ∈ insert x Q, Permitted G (insert x Q) v) ∧
        ∀ w, P.Trial G r K s b x w →
          let t := exchange s b x w
          t ∈ A ∧ ∃ U ∈ ores G (t b), w ∈ U ∧ Disjoint W U ∧
            ores G (t b) = insert U ((ores G (s b)).erase W)

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
include m sel

theorem rotation (few : P.Fewest G r K b s) (pos : (ores G (s b)).Nonempty) :
    ∃ A, P.Rotates G r K b A := by
  refine ⟨{u | P.Fewest G r K b u ∧ (ores G (u b)).Nonempty},⟨s,few,pos⟩,?_⟩
  rintro u ⟨min,ne⟩
  refine ⟨min,ne,?_⟩
  intro W mem
  obtain ⟨J,dec,q,ore⟩ := pool_quiet m sel min mem
  refine ⟨J,dec,q,ore,?_⟩
  intro T x y d
  obtain ⟨w,t⟩ := nine_trial m sel min.1 q.1 q.2.1 q.2.2.2 d
  refine ⟨two_trials m sel min q d mem,shift_five m sel min q d t mem,?_⟩
  intro v e
  obtain ⟨next,U,hu,h⟩ := nine_shift m sel min q d e mem
  exact ⟨⟨next,U,hu⟩,U,hu,h⟩

theorem colour_or_rotate (bound : CoreBalance) (b : Bool) (cur : (P.chosen G r).current K s) :
    (∃ t, ReflTransGen (P.Allowed G r K b) s t ∧ ColOn G (t b) 4) ∨
    ∃ A, P.Rotates G r K b A := by
  classical
  obtain ⟨u,p,few⟩ := fewest_exists b cur
  by_cases pos : (ores G (u b)).Nonempty
  · exact .inr (rotation m sel few pos)
  left
  cases isEmpty_or_nonempty V with
  | inl empty => exact ⟨s,.refl,fun _ => 0,fun v => isEmptyElim v,fun v => isEmptyElim v⟩
  | inr inhabited =>
    obtain ⟨t,path,sink⟩ := terminal_exists (P.Move G r K b) u
    let h : P.State G r K := ⟨t,reach_current few.1 (move_allowed path)⟩
    let : Nonempty (Position h b) := ⟨⟨h,.refl⟩⟩
    have law : (board h b).Rules G := rules m sel sink
    obtain ⟨pres,a,ok,sep⟩ := Board.separate law
    have walk := path.trans a.path
    refine ⟨a.state.val,p.trans (move_allowed walk),?_⟩
    by_contra fail
    obtain ⟨W,sub,J,le,crit,_⟩ := exists_criticalOn fail
    let j : Report h b := ⟨a,J,Classical.decRel _,W,sub,le,crit⟩
    by_cases ore : FiveOreOn j.graph j.vertices
    · obtain ⟨F,dec,q,o⟩ := sink_pool m sel few.1 walk (sink_at sink a.path)
        (mem_ores.mpr ⟨_,j.dec,j.witness,ore⟩)
      exact pos ⟨_,mem_ores.mpr ⟨F,dec,q.1,o⟩⟩
    have example12 : TwoExits.Example12 j.graph j.vertices :=
      ⟨j.witness.critical,capJ m a.state.property j.witness,
        clusters m a.state.property j.witness sel,sparse_fours m sel a.state.property j.witness,ore⟩
    obtain ⟨data⟩ := balanced_shape m sel a.state.property j.witness (bound.extend example12)
    obtain ⟨red⟩ := j.reduce m sel sink (p := pres) ok data
    exact red.impossible (show (board h b).occurs a j from rfl) sep

omit sel in
theorem preserve_other {t} (cur : (P.chosen G r).current K s)
    (path : ReflTransGen (P.Allowed G r K b) s t)
    (col : ColOn G (s (!b)) 4) : ColOn G (t (!b)) 4 := by
  induction path with
  | refl => exact col
  | tail path step ih =>
    obtain ⟨f⟩ := step.1.preserve ((reach_current cur path).1.1.1 b).1 m.degree_le
    exact (colOn_iff G _ 4).mpr (Colorable.of_hom f ((colOn_iff G _ 4).mp ih))

theorem colour_or_rotation (bound : CoreBalance) : G.Colorable 8 ∨ ∃ b A, P.Rotates G r K b A := by
  obtain ⟨s,cur⟩ := sel.separated.realized.2
  rcases colour_or_rotate m sel bound false cur with ⟨t,p,c⟩ | h
  · have ct := reach_current cur p
    rcases colour_or_rotate m sel bound true ct with ⟨u,q,d⟩ | h
    · left
      have cs := (reach_current ct q).1.1.1 true
      have e : univ \ u true = u false := by
        ext v
        simp only [mem_sdiff,mem_univ,true_and]
        exact ⟨fun no => (cs.2 v).resolve_left no,fun i => Finset.disjoint_right.mp cs.1.disj i⟩
      apply ThreeEdges.combine d
      rw [e]
      exact preserve_other m ct q c
    exact .inr ⟨true,h⟩
  exact .inr ⟨false,h⟩

def RotationInput : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Reverse.Minimum G → ∀ (P : Policy V) (r : Sides V) (K : Holds V),
      P.Selected G r K → ∀ b A, ¬ P.Rotates G r K b A

omit m sel in
theorem from_rotation (bound : CoreBalance) (no : RotationInput) (k : ℕ) (hk : 9 ≤ k) : Bridge.BKat k := by
  apply Bridge.all_of_nine _ k hk
  by_contra fail
  obtain ⟨V,ft,eq,G,adj,mule⟩ := exists_mule fail
  have min := Reverse.minimum_of_mule mule
  obtain ⟨P,r,K,h⟩ := selection min
  obtain ⟨b,A,rot⟩ := (colour_or_rotation min h bound).resolve_left mule.not_colorable
  exact no V G min P r K h b A rot

#print axioms colour_or_rotation
#print axioms from_rotation
#check @from_rotation
end ThreeEdges.Support.Policy
