import Partition.LinkedContacts

/-! # A353 v2 VII §3. A finite fixed-D system indexing every four by transport -/

namespace BK9.V3.Partition
open Finset Relation

/-- All indices use the very same ambient permutation. The image of an
initial four is its current set of occupants. -/
structure Lift (V : Type) where
  state : Position V
  perm : Equiv.Perm V

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {x y : V} {p q : Position V} {D I : Finset V}
  {l k n : Lift V}

omit [DecidableEq V] in
noncomputable instance : Finite (Lift V) := by
  classical
  let f (l : Lift V) := (l.state,(l.perm : V → V))
  apply Finite.of_injective f
  intro a b h
  cases a; cases b
  simp [f] at h ⊢
  exact h

def Lift.start (q : Position V) : Lift V := ⟨q,Equiv.refl _⟩

def Lift.rows (l : Lift V) (I : Finset V) := I.image l.perm

def Lift.advance (l : Lift V) (x y : V) (r : Position V) : Lift V :=
  ⟨r,l.perm.trans (Equiv.swap y x)⟩

def Transit (G : SimpleGraph V) [DecidableRel G.Adj] (p : Position V)
    (D : Finset V) (l k : Lift V) : Prop :=
  ∃ x y, Initiate G p D l.state x y k.state ∧ k.perm = l.perm.trans (Equiv.swap y x)

structure Stage (G : SimpleGraph V) [DecidableRel G.Adj] (p : Position V)
    (D : Finset V) (l : Lift V) : Prop where
  tied : Tied G p l.state
  declared : Declared G l.state D
  terminal : Terminal (Transit G p D) l

omit [Fintype V] in
theorem Lift.rows_start (q : Position V) (I : Finset V) : (Lift.start q).rows I = I := by
  simp [Lift.start,Lift.rows]

omit [Fintype V] in
theorem Lift.index (l : Lift V) (R : Finset V) : ∃ I, l.rows I = R :=
  ⟨R.image l.perm.symm,by simp [Lift.rows,image_image,Function.comp_def]⟩

omit [Fintype V] in
theorem Lift.rows_inj (l : Lift V) : Function.Injective l.rows := by
  intro I K eq
  have back (R : Finset V) : (l.rows R).image l.perm.symm = R := by
    simp [Lift.rows,image_image,Function.comp_def]
  rw [← back I,eq,back]

omit [Fintype V] in
theorem Lift.rows_change (eq : k.perm = l.perm.trans (Equiv.swap y x)) (I : Finset V) :
    k.rows I = (l.rows I).image (Equiv.swap y x) := by
  simp [Lift.rows,eq,image_image,Function.comp_def]

theorem transit_invariant (m : Reverse.Minimum G) (t : Tied G p l.state)
    (d : Declared G l.state D) (path : ReflTransGen (Transit G p D) l k) :
    Tied G p k.state ∧ Declared G k.state D := by
  cases path with
  | refl => exact ⟨t,d⟩
  | tail _ step =>
    obtain ⟨_,_,a,_⟩ := step
    exact ⟨(a.wide m).target m,a.after m⟩

theorem Stage.reached (g : Stage G p D l) (m : Reverse.Minimum G)
    (path : ReflTransGen (Transit G p D) l k) : Stage G p D k := by
  have data := transit_invariant m g.tied g.declared path
  exact ⟨data.1,data.2,fun _ walk => (g.terminal _ (path.trans walk)).trans path⟩

theorem Initiate.advance {r : Position V} (a : Initiate G p D l.state x y r) :
    Transit G p D l (l.advance x y r) := ⟨x,y,a,rfl⟩

theorem stage_exists (m : Reverse.Minimum G) (t : Tied G p q) (d : Declared G q D) :
    ∃ l, ReflTransGen (Transit G p D) (Lift.start q) l ∧ Stage G p D l := by
  obtain ⟨l,walk,term⟩ := terminal_exists (Transit G p D) (Lift.start q)
  obtain ⟨t',d'⟩ := transit_invariant m t d walk
  exact ⟨l,walk,t',d',term⟩

theorem transit_restricted (m : Reverse.Minimum G) (path : ReflTransGen (Transit G p D) l k) :
    ReflTransGen (Restricted G p) l.state k.state := by
  induction path with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨_,_,a,_⟩ := step
    exact ih.trans ((a.wide m).transport m).1

end BK9.V3.Partition
