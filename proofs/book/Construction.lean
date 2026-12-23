import Book
import Labels
import Initial
import Partition.FilledState

/-!
# From local partition data to the three-edge proof

The initial partition, support selection, preservation of the other
colouring, and the final two walks are proved here or in the imports.
The remaining hypotheses concern the local geometry of the family.
-/

namespace ThreeEdges
open Finset SimpleGraph BK9 BK9.V3
open BK9.V3.Partition (Primary Filled Witness)

variable {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Start from a filled primary minimum in the existing partition library. -/
theorem initial (m : Reverse.Minimum G) :
    ∃ s : Sides V, ∀ b, Primary G (s b) (s (!b)) ∧ Filled (s b) (s (!b)) := by
  obtain ⟨_,q,c,fill⟩ := Partition.filled_exists m
  have h := (c.stable m).primary
  refine ⟨fun b => if b then q.H else q.B,?_⟩
  rintro (_ | _)
  · exact ⟨h,fill⟩
  · exact ⟨h.flip,fun v => (fill v).symm⟩

namespace Support

/-- A step on side b is initiated by a genuine witness high. -/
def Step (G : SimpleGraph V) [DecidableRel G.Adj] (b : Bool) (s t : Sides V) :=
  ∃ (J : SimpleGraph V) (_ : DecidableRel J.Adj), ∃ W x y, Witness G (s b) J W ∧
    x ∈ W ∧ 5 ≤ degIn J W x ∧ y ∈ anchors G (s (!b)) x ∧
    t b = insert y ((s b).erase x) ∧ t (!b) = insert x ((s (!b)).erase y)

omit [Fintype V] in
private theorem replace {Y Z : Finset V} {x y : V}
    (four : G.IsNClique 4 (anchors G Y x)) (hy : y ∈ anchors G Y x)
    (eq : Z = insert x (Y.erase y)) :
    Nonempty (G.induce (Z : Set V) →g G.induce (Y : Set V)) := by
  classical
  have old {v : V} (hv : v ∈ Z) (ne : v ≠ x) : v ∈ Y.erase y := by
    rw [eq] at hv
    exact (mem_insert.mp hv).resolve_left ne
  let f (v : V) := if v = x then y else v
  have ok (v : V) (hv : v ∈ Z) : f v ∈ Y := by
    unfold f
    split
    · exact (mem_anchors.mp hy).1
    · exact mem_of_mem_erase (old hv (by assumption))
  have link {v : V} (hv : v ∈ Z) (e : G.Adj x v) : G.Adj y v := by
    obtain ⟨ne,m⟩ := mem_erase.mp (old hv e.ne.symm)
    exact four.isClique hy (mem_anchors.mpr ⟨m,e⟩) ne.symm
  refine ⟨⟨fun v => ⟨f v,ok _ v.property⟩,?_⟩⟩
  intro u v e
  change G.Adj u.val v.val at e
  change G.Adj (f u.val) (f v.val)
  unfold f
  split_ifs with a b b
  · exact (e.ne (a.trans b.symm)).elim
  · exact link v.property (a ▸ e)
  · exact (link u.property (b ▸ e.symm)).symm
  · exact e

theorem Step.preserve {s t : Sides V} {b : Bool} (move : Step G b s t)
    (p : Primary G (s b) (s (!b))) (degree : ∀ v, G.degree v ≤ 9) :
    Nonempty (G.induce (t (!b) : Set V) →g G.induce (s (!b) : Set V)) := by
  obtain ⟨J,dec,W,x,y,w,hx,high,hy,_,eq⟩ := move
  exact replace (w.saturated p (degree x) hx high).2.2.2 hy eq

/-- This application of separation allows the two highs to come
from different critical subgraphs of the same state. -/
theorem high_support {F : System V I} {K : Holds V} (localData : F.Local G)
    (sep : F.Separated G K) (degree : ∀ v, G.degree v ≤ 9)
    {s : Sides V} (cs : F.current K s) {b : Bool} {x y : V}
    (hx : Partition.High G (s b) x) (hy : Partition.High G (s b) y) (adj : G.Adj x y) :
    anchors G (s (!b)) x = anchors G (s (!b)) y := by
  have release {z} (hz : Partition.High G (s b) z) : Release G (s b) z := by
    obtain ⟨J,W,w,m,dec,d⟩ := hz
    exact ⟨w.sub m,(w.saturated ((localData.state cs).2 b).1 (degree z) m d).1⟩
  exact sep.common s cs b x y (release hx) (release hy) adj

/-- The remaining sink data can use any further restriction of the
selected family, such as balance and maximality of the release count. -/
structure Actions (G : SimpleGraph V) [DecidableRel G.Adj] (F : System V I) (K : Holds V) where
  State : Type
  finite : Fintype State
  start : State
  atState : State → Sides V
  current : ∀ u, F.current K (atState u)
  step : Bool → State → State → Prop
  legal : ∀ b u v, step b u v → Step G b (atState u) (atState v)
  data : ∀ b u, Sink (step b) u →
    Nonempty (Side G (fun v => atState v b) (step b) u)

theorem Actions.family {F : System V I} {K : Holds V} (a : Actions G F K)
    (loc : F.Local G) (degree : ∀ v, G.degree v ≤ 9) : Nonempty (Family G) := by
  refine ⟨⟨a.State,a.finite,a.start,fun u => a.atState u false,a.step false,a.step true,
    fun u v e => (a.legal true u v e).preserve ((loc.state (a.current u)).2 true).1 degree,
    a.data false,?_⟩⟩
  have right : (fun v => univ \ a.atState v false) = (fun v => a.atState v true) := by
    funext v
    obtain ⟨p,fill⟩ := (loc.state (a.current v)).2 false
    ext x
    simp only [mem_sdiff,mem_univ,true_and]
    exact ⟨fun out => (fill x).resolve_left out,fun m => Finset.disjoint_right.mp p.disj m⟩
  rw [right]
  exact a.data true

/-- The cross-state support conclusion supplied to the geometry of the endgame. -/
def Clustered (F : System V I) (G : SimpleGraph V) [DecidableRel G.Adj] (K : Holds V) :=
  ∀ b, ∃ D : V → Finset V, ∀ x y, F.Potential G K b x → F.Potential G K b y →
    x ≠ y → (G.Adj x y ↔ D x = D y)

/-- What the endgame still needs after selection, independent of
how the initial partitions were obtained. -/
structure Finish (G : SimpleGraph V) [DecidableRel G.Adj] (system : System V I) : Prop where
  labels : ∀ K, system.Separated G K → ∀ b, ∃ D, system.Labels G K b D
  actions : ∀ K, system.Separated G K → Clustered system G K → Nonempty (Actions G system K)

structure Preparation (G : SimpleGraph V) [DecidableRel G.Adj] where
  Index : Type
  eq : DecidableEq Index
  system : System V Index
  rules : system.Local G
  finish : Finish G system

/-- Local shape and motion hypotheses before minimization of the score. -/
structure Geometry (G : SimpleGraph V) [DecidableRel G.Adj] where
  Index : Type
  Label : Type
  eq : DecidableEq Index
  dec : DecidableEq Label
  finite : Fintype Label
  frame : Frame V Index Label
  shape : frame.Geometry G
  finish : Finish G (frame.system G)

def Geometry.prepare (d : Geometry G) (m : Reverse.Minimum G) : Preparation G :=
  let : DecidableEq d.Index := d.eq
  let : DecidableEq d.Label := d.dec
  let : Fintype d.Label := d.finite
  ⟨_,d.eq,d.frame.system G,Frame.local_of_geometry m d.shape,d.finish⟩

theorem Preparation.family (p : Preparation G) (degree : ∀ v, G.degree v ≤ 9) :
    Nonempty (Family G) := by
  let : DecidableEq p.Index := p.eq
  obtain ⟨K,sep⟩ := System.separate p.rules degree
  have clusters : Clustered p.system G K := by
    intro b
    obtain ⟨D,d⟩ := p.finish.labels K sep b
    exact ⟨D,fun _ _ => System.potential_iff p.rules d sep⟩
  obtain ⟨a⟩ := p.finish.actions K sep clusters
  exact a.family p.rules degree

end Support

def Input (D : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], Type 1) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Reverse.Minimum G → ∀ s : Sides V,
    (∀ b, Primary G (s b) (s (!b)) ∧ Filled (s b) (s (!b))) →
      Nonempty (D G)

abbrev LocalInput := Input Support.Preparation
abbrev GeometryInput := Input Support.Geometry

theorem partition_of_local (prepare : LocalInput) : PartitionInput := by
  intro V ft eq G adj m
  obtain ⟨s,start⟩ := initial m
  obtain ⟨p⟩ := prepare V G m s start
  exact p.family m.degree_le

theorem from_local (prepare : LocalInput) (k : ℕ) (hk : 9 ≤ k) : Bridge.BKat k :=
  borodin_kostochka (partition_of_local prepare) k hk

theorem from_geometry (data : GeometryInput) (k : ℕ) (hk : 9 ≤ k) : Bridge.BKat k := by
  apply from_local _ k hk
  intro V ft eq G adj m s full
  obtain ⟨d⟩ := data V G m s full
  exact ⟨d.prepare m⟩

#print axioms initial
#print axioms Support.high_support
#print axioms Support.Step.preserve
#print axioms partition_of_local
#print axioms from_local
#check @from_local
#print axioms from_geometry
#check @from_geometry
end ThreeEdges
