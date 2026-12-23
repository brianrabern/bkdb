import PairedTrial

/-! # A fixed domain supplies all trials along a walk -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

open Relation
variable {t : Sides V}

/-- Walks on one side use actual high departures. A trial is allowed
to test the family even when no witness authorizes a departure. -/
def Move (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) (b : Bool) (s t : Sides V) :=
  ∃ (J : SimpleGraph V) (_ : DecidableRel J.Adj), ∃ W x w,
    P.Departure G r K s b x w J W ∧ t = exchange s b x w ∧ (P.chosen G r).current K t

/-- A domain needs no decoration on later positions. Its members
share one name or two opposing records, are unheld, and release whenever here. -/
structure Domain (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) (b : Bool) (D U : Finset V) (s : Sides V) : Prop where
  cur : (P.chosen G r).current K s
  roster : ((∀ v ∈ U, P.Player G r v) ∧ (∀ v ∈ U, P.name G r v = some (b,D))) ∨
    ∃ E, P.has G r b E ∧ P.has G r (!b) D ∧ ∀ v ∈ U, Large G v ∧ v ∈ E ∧ v ∈ D
  loose : ∀ v ∈ U, (v,!b) ∉ K
  release : ∀ v ∈ U, v ∈ s b → Release G (s b) v

variable {U : Finset V}

theorem Domain.restrict (a : P.Domain G r K b D U s) (sub : T ⊆ U) :
    P.Domain G r K b D T s := by
  refine ⟨a.cur,?_,fun _ h => a.loose _ (sub h),fun _ h => a.release _ (sub h)⟩
  rcases a.roster with ⟨pl,n⟩ | ⟨E,e,d,h⟩
  · exact .inl ⟨fun _ k => pl _ (sub k),fun _ k => n _ (sub k)⟩
  exact .inr ⟨E,e,d,fun _ k => h _ (sub k)⟩

theorem Move.legal (e : P.Move G r K b s t) : Step G b s t := by
  obtain ⟨J,dec,W,x,w,d,rfl,_⟩ := e
  refine ⟨J,dec,W,x,w,d.witness,d.mem,d.high,d.hit,by simp [exchange],?_⟩
  cases b <;> simp [exchange]

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
include m sel

theorem Domain.along (a : P.Domain G r K b D U s)
    (path : ReflTransGen (P.Move G r K b) s t) : P.Domain G r K b D U t := by
  induction path with
  | refl => exact a
  | tail _ e ih =>
    obtain ⟨J,dec,W,x,w,d,rfl,next⟩ := e
    refine ⟨next,a.roster,a.loose,?_⟩
    intro v hv vs
    simp only [exchange,↓reduceIte] at vs
    rcases mem_insert.mp vs with rfl | h
    · exact (d.enters m next).1
    exact d.persists m sel next (ih.release v hv (mem_of_mem_erase h)) (mem_erase.mp h).1

/-- Which members are here and which are spares can change arbitrarily. -/
theorem Domain.trial (a : P.Domain G r K b D U s)
    (xu : x ∈ U) (xs : x ∈ s b) (wu : w ∈ U) (ws : w ∈ s (!b)) :
    P.Trial G r K s b x w := by
  let d := P.splitSix G r
  have br := sel.best
  have cs : P.optimal G r d s := a.cur.1
  have rx := a.release _ xu xs
  have avail : P.Movable G s b x ∧ w ∈ anchors G (s (!b)) x ∧
      P.optimal G r d (exchange s b x w) := by
    rcases a.roster with ⟨pl,n⟩ | ⟨E,e,h,all⟩
    · have mob := (mobile_iff m br cs.1 rx).mpr ⟨pl _ xu,D,n _ xu⟩
      have key := read_name m br cs.1 mob rx
      have same := (n _ wu).trans ((n _ xu).symm.trans key)
      have inside := (mem_pool d (s (!b))).mpr ⟨ws,pl _ wu,same⟩
      exact ⟨.inl mob.1,((candidates d m br cs.1 mob rx).mp inside).1,
        (free_room m br sel.backed cs rx mob.1).2 w inside⟩
    obtain ⟨big,xe,xd⟩ := all _ xu
    obtain ⟨_,we,wd⟩ := all _ wu
    obtain ⟨hit,_,keep⟩ := paired_swap m br cs e h rx big xe xd we wd ws
    exact ⟨.inr big,hit,keep⟩
  obtain ⟨off,hit,keep⟩ := avail
  have no := System.unheld sel.rules m.degree_le a.cur sel.separated.realized.1 rx
  refine ⟨a.cur,rx,off,hit,keep,?_⟩
  intro v c h
  by_cases e : c = b
  · subst c
    simp only [exchange,↓reduceIte]
    exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => no (e ▸ h),a.cur.2 _ _ h⟩)
  have other : c = !b := Bool.eq_not_of_ne e
  subst c
  simp only [exchange,ite_eq_right e]
  exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => a.loose _ wu (e ▸ h),a.cur.2 _ _ h⟩)

theorem Domain.exchange_high (a : P.Domain G r K b D U s)
    (xu : x ∈ U) (wu : w ∈ U) (ws : w ∈ s (!b))
    (j : Witness G (s b) J W) (xw : x ∈ W) (hi : 5 ≤ degIn J W x)
    (mate : ∃ y, Release G (s b) y ∧ G.Adj x y) (safe : (¬ Detachable J W x) ∨ W.card = 9) :
    P.Move G r K b s (exchange s b x w) := by
  have test := a.trial m sel xu (j.sub xw) wu ws
  exact ⟨J,_,W,x,w,⟨a.cur,j,xw,hi,test.movable,test.hit,mate,safe⟩,rfl,test.next⟩

theorem Domain.persistent (a : P.Domain G r K b D U s)
    (path : ReflTransGen (P.Move G r K b) s t)
    (xu : x ∈ U) (xs : x ∈ t b) (wu : w ∈ U) (ws : w ∈ t (!b)) :
    P.Trial G r K t b x w ∧
      ∀ (J : SimpleGraph V) (W : Finset V), Witness G (t b) J W →
        ∀ z ∈ W, z ≠ x → G.Adj w z → G.Adj x z := by
  have test := (a.along m sel path).trial m sel xu xs wu ws
  refine ⟨test,?_⟩
  classical
  exact fun _ _ j _ hz ne e => test.sees m sel j hz ne e

/-- At a sink the fixed vertices are literally the same set. -/
noncomputable def fixed (G : SimpleGraph V) [DecidableRel G.Adj] (s : Sides V) (b : Bool) : Finset V := by
  classical
  exact (s b).filter fun v => ¬ Release G (s b) v

theorem fixed_sub (path : ReflTransGen (P.Move G r K b) s t) :
    fixed G t b ⊆ fixed G s b := by
  classical
  induction path with
  | refl => exact Subset.rfl
  | tail _ e ih =>
    obtain ⟨J,dec,W,x,w,d,rfl,next⟩ := e
    intro v hv
    apply ih
    obtain ⟨h,no⟩ := mem_filter.mp hv
    simp only [exchange,↓reduceIte] at h
    rcases mem_insert.mp h with rfl | k
    · exact (no (d.enters m next).1).elim
    exact mem_filter.mpr ⟨(mem_erase.mp k).2,fun r => no (d.persists m sel next r (mem_erase.mp k).1)⟩

theorem fixed_eq (sink : Sink (P.Move G r K b) s)
    (path : ReflTransGen (P.Move G r K b) s t) : fixed G t b = fixed G s b :=
  Subset.antisymm (fixed_sub m sel path) (fixed_sub m sel (sink _ path))

#print axioms Domain.persistent
#print axioms Domain.exchange_high
#print axioms fixed_eq
end ThreeEdges.Support.Policy
