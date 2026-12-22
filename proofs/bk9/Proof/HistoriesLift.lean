import HistoriesChoice
import Partition.Lift

/-! VII §§3–4. A terminal class is finite even when the indices are
remembered. A mobile row on B must miss D, since a row of H seeing D
could never depart on the return walk. -/

namespace BK9.V3.Histories
open Finset Relation BK9.V3.Partition

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {p q r : Position V} {L K N : Lift V}
  {x y u v d i : V} {D I R : Finset V}

theorem project (m : Reverse.Minimum G) (path : ReflTransGen (Transit G p D) L K) :
    ∃ l, Walk (Wide G p) L.state l K.state := by
  induction path with
  | refl => exact ⟨[],.nil _⟩
  | tail _ step ih =>
    obtain ⟨l,h⟩ := ih
    obtain ⟨x,y,a,_⟩ := step
    exact ⟨_,h.append (.single (a.wide m))⟩

theorem project_follow (m : Reverse.Minimum G)
    {test : Finset V → Position V → V → Prop}
    {sound : ∀ ⦃D q v⦄, Stage G p q D → test D q v → Declare G (Wide G p) q D v}
    (path : ReflTransGen (Transit G p D) L K) :
    ReflTransGen (Follow (fixedRules m p test sound) D) L.state K.state := by
  induction path with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨x,y,a,_⟩ := step
    exact ih.tail ⟨x,y,a⟩

def Mobile (G : SimpleGraph V) [DecidableRel G.Adj] (p : Position V) (D : Finset V)
    (L : Lift V) (u : V) : Prop :=
  ∃ K, ReflTransGen (Transit G p D) L K ∧ u ∈ K.state.H

theorem Mobile.move (h : Mobile G p D L u) (m : Reverse.Minimum G) (t : Tied G p L.state)
    (hu : u ∈ L.state.B) : CanMove (Wide G p) L.state u := by
  obtain ⟨K,path,there⟩ := h
  obtain ⟨l,walk⟩ := project m path
  refine ⟨l,K.state,walk,?_⟩
  by_contra avoid
  have mem := (walk.unchanged (wide m p) m hu avoid).1
  exact disjoint_left.mp ((walk.tied m t).stable m).primary.disj mem there

theorem Mobile.before (h : Mobile G p D K u)
    (path : ReflTransGen (Transit G p D) L K) : Mobile G p D L u := by
  obtain ⟨N,walk,mem⟩ := h
  exact ⟨N,path.trans walk,mem⟩

theorem Mobile.entrant (h : Initiate G p D L.state x y r) (m : Reverse.Minimum G) :
    Mobile G p D L y := by
  refine ⟨L.advance x y r,.single h.advance,?_⟩
  change y ∈ r.H
  rw [(h.wide m).right]; exact mem_insert_self _ _

theorem stays (m : Reverse.Minimum G) (path : ReflTransGen (Transit G p D) L K)
    (hu : u ∈ L.state.H) (hd : d ∈ D) (e : G.Adj u d) : u ∈ K.state.H := by
  induction path with
  | refl => exact hu
  | tail _ step ih =>
    obtain ⟨x,y,a,_⟩ := step
    rw [(a.wide m).right]
    exact mem_insert_of_mem (mem_erase.mpr ⟨fun eq => a.misses m d hd (eq ▸ e),ih⟩)

theorem Mobile.miss (h : Mobile G p D L u) (m : Reverse.Minimum G)
    (g : BK9.V3.Partition.Stage G p D L) (hu : u ∈ L.state.B) :
    ∀ d ∈ D, ¬ G.Adj u d := by
  obtain ⟨K,path,mem⟩ := h
  exact fun d hd e => disjoint_left.mp (g.tied.stable m).primary.disj hu
    (stays m (g.terminal _ path) mem hd e)

/-- The permutation fixes the original index of every immobile row. -/
theorem stationary (m : Reverse.Minimum G) (path : ReflTransGen (Transit G p D) L K)
    (still : ¬ Mobile G p D L u) : K.perm (L.perm.symm u) = u := by
  induction path with
  | refl => exact L.perm.apply_symm_apply _
  | @tail M N path step ih =>
    obtain ⟨x,y,a,perm⟩ := step
    have ux : u ≠ x := fun eq => still ⟨M,path,eq.symm ▸ ((a.wide m).effect m).own⟩
    have uy : u ≠ y := fun eq => still (eq.symm ▸ (Mobile.entrant a m).before path)
    rw [perm,Equiv.trans_apply,ih,Equiv.swap_apply_of_ne_of_ne uy ux]

theorem remains (m : Reverse.Minimum G) (path : ReflTransGen (Transit G p D) L K)
    (still : ¬ Mobile G p D L u) (hu : u ∈ L.rows I) : u ∈ K.rows I := by
  obtain ⟨v,hv,eq⟩ := mem_image.mp hu
  exact mem_image.mpr ⟨v,hv,by simpa [← eq] using stationary m path still⟩

noncomputable def mobileRows (G : SimpleGraph V) [DecidableRel G.Adj] (p : Position V)
    (D : Finset V) (L : Lift V) (I : Finset V) : Finset V := by
  classical
  exact (L.rows I).filter (Mobile G p D L)

@[simp] theorem mem_mobileRows : u ∈ mobileRows G p D L I ↔ u ∈ L.rows I ∧ Mobile G p D L u := by
  classical
  simp [mobileRows]

theorem mobile_mono (m : Reverse.Minimum G) (path : ReflTransGen (Transit G p D) L K)
    (I : Finset V) : (mobileRows G p D K I).card ≤ (mobileRows G p D L I).card := by
  let f := K.perm.symm.trans L.perm
  have sub : (mobileRows G p D K I).image f ⊆ mobileRows G p D L I := by
    intro u hu
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    obtain ⟨row,mob⟩ := mem_mobileRows.mp ha
    apply mem_mobileRows.mpr
    constructor
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp row
      simpa [f,Lift.rows] using mem_image_of_mem L.perm hv
    by_contra no
    have eq : a = f a := by simpa [f] using stationary m path no
    exact no (eq ▸ mob.before path)
  simpa [card_image_of_injective _ f.injective] using card_le_card sub

end BK9.V3.Histories
