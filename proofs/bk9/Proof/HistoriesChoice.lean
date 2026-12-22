import HistoriesCarry
import Partition.FixedD

/-! VII §4. Choice of orientation before fixing the declaration tests,
followed by maximality for the desired tests. -/

namespace BK9.V3.Histories
open Finset Relation BK9.V3.Partition

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q r s t p : Position V} {l k : Trace V}
  {x a u v : V} {D E : Finset V} {A : Rules G p}

def HasWitness (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ (J : SimpleGraph V) (T : Finset V), Witness G S J T ∧
    ∀ ⦃u v⦄, J.Adj u v → u ∈ T ∧ v ∈ T

omit [DecidableRel G.Adj] in
theorem failure_iff {S : Finset V} : ¬ ColOn G S 4 ↔ HasWitness G S := by
  constructor
  · intro fail
    obtain ⟨T,sub,J,le,crit,edges⟩ := exists_criticalOn fail
    exact ⟨J,T,⟨sub,le,crit⟩,edges⟩
  rintro ⟨J,T,w,_⟩ h
  exact w.critical.bad (colOn_of_subgraph h w.sub (fun _ _ _ _ e => w.edges e))

/-- A side is chosen once and for all, uniformly over every rule set
justified by the initiation and node conditions. Includes the empty history. -/
def Compulsory (G : SimpleGraph V) [DecidableRel G.Adj] (p q : Position V) : Prop :=
  ∀ (A : Rules G p) ⦃l r D⦄, History A q l r D → ¬ ColOn G (r.H \ D) 4

theorem choose (m : Reverse.Minimum G) (t : Tied G p q) :
    Compulsory G p q ∨ Compulsory G p.flip q.flip := by
  by_cases h : Compulsory G p q
  · exact .inl h
  unfold Compulsory at h
  push Not at h
  obtain ⟨A,l,r,D,left,c⟩ := h
  exact .inr fun _ _ _ _ right d => left.incompatible m t right c d

theorem compulsory_exists (m : Reverse.Minimum G) :
    ∃ p q, Tied G p q ∧ Compulsory G p q := by
  obtain ⟨p,q,t⟩ := tied_exists m
  rcases choose m t with h|h
  · exact ⟨p,q,t,h⟩
  exact ⟨_,_,t.flip,h⟩

theorem Compulsory.witness (h : Compulsory G p q) (path : History A q l r D) :
    HasWitness G (r.H \ D) := failure_iff.mp (h A path)

def Follow (A : Rules G p) (D : Finset V) (q r : Position V) : Prop :=
  ∃ x a, A.initiate D q x a r

theorem History.follow (h : History A q l r D) (path : ReflTransGen (Follow A D) r s) :
    ∃ k, History A q k s D := by
  induction path with
  | refl => exact ⟨l,h⟩
  | tail _ step ih =>
    obtain ⟨k,j⟩ := ih
    obtain ⟨x,a,act⟩ := step
    exact ⟨_,j.step act⟩

/-- Maximal number of declarations, with an actual reaching history. -/
structure Maximal (A : Rules G p) (q r : Position V) (D : Finset V) : Prop where
  reached : ∃ l, History A q l r D
  max : ∀ ⦃l s E⦄, History A q l s E → E.card ≤ D.card

theorem maximal_exists (A : Rules G p) (q : Position V) :
    ∃ r D, Maximal A q r D := by
  classical
  let sets := (univ : Finset (Finset V)).filter fun E => ∃ l r, History A q l r E
  have empty : ∅ ∈ sets := mem_filter.mpr ⟨mem_univ _,[],q,.start⟩
  obtain ⟨D,mem,hi⟩ := exists_max_image sets card ⟨_,empty⟩
  obtain ⟨l,r,h⟩ := (mem_filter.mp mem).2
  exact ⟨r,D,⟨_,h⟩,fun l' s E j => hi E (mem_filter.mpr ⟨mem_univ _,l',s,j⟩)⟩

theorem Maximal.next (best : Maximal A q r D) (path : ReflTransGen (Follow A D) r s) :
    Maximal A q s D := by
  obtain ⟨l,h⟩ := best.reached
  exact ⟨h.follow path,best.max⟩

structure Final (A : Rules G p) (r : Position V) (D : Finset V) : Prop extends Stage G p r D where
  witness : HasWitness G (r.H \ D)
  none : ∀ v, ¬ A.declare D r v

theorem Maximal.final (best : Maximal A q r D) (m : Reverse.Minimum G) (t : Tied G p q)
    (c : Compulsory G p q) : Final A r D := by
  obtain ⟨l,h⟩ := best.reached
  have state := h.stage m t
  refine ⟨state,c.witness h,?_⟩
  intro v mark
  have out := (mem_sdiff.mp (A.mark state mark).mem).2
  have le := best.max (h.mark mark)
  rw [card_insert_of_notMem out] at le
  omega

theorem Stage.declared (h : Stage G p q D) : Declared G q D :=
  ⟨h.sub,h.small,h.off⟩

/-- For a supplied test one need only verify the declaration consequences.
The concrete initiation is always that of VII §1. -/
def fixedRules (m : Reverse.Minimum G) (p : Position V)
    (test : Finset V → Position V → V → Prop)
    (sound : ∀ ⦃D q v⦄, Stage G p q D → test D q v → Declare G (Wide G p) q D v) :
    Rules G p where
  initiate := Initiate G p
  declare := test
  step := fun _ _ _ _ _ _ a => ⟨a.wide m,a.out,a.misses m⟩
  mark := sound

/-- A witness and two pools meeting the sufficient declaration tests.
This also works before entering a terminal component. -/
structure Eligible (G : SimpleGraph V) [DecidableRel G.Adj] (p : Position V)
    (D : Finset V) (q : Position V) (v : V) : Prop where
  witness : ∃ J T, Witness G (q.H \ D) J T ∧ v ∈ T
  off : Off q.right v
  small : ¬ Large G v
  pools : ∃ R O P Q, Node G (Wide G p) q D v R O ∧ Node G (Wide G p) q D v P Q ∧ Disjoint R P

theorem Eligible.declare (e : Eligible G p D q v) : Declare G (Wide G p) q D v := by
  classical
  obtain ⟨J,T,w,hv⟩ := e.witness
  exact ⟨w.sub hv,e.off,e.small,(w.lower hv).trans (degIn_mono w.sub _),e.pools⟩

def rules (m : Reverse.Minimum G) (p : Position V) : Rules G p :=
  fixedRules m p (Eligible G p) (fun _ _ _ _ e => e.declare)

theorem compulsory_maximum (m : Reverse.Minimum G) :
    ∃ p q r D, Tied G p q ∧ Compulsory G p q ∧ Maximal (rules m p) q r D ∧
      ∀ s, ReflTransGen (fun a b => ∃ x y, Initiate G p D a x y b) r s →
        Final (rules m p) s D := by
  obtain ⟨p,q,t,c⟩ := compulsory_exists m
  obtain ⟨r,D,best⟩ := maximal_exists (rules m p) q
  exact ⟨p,q,r,D,t,c,best,fun _ path => (best.next path).final m t c⟩

end BK9.V3.Histories
