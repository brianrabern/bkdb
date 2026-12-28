import Slides

/-! A smallest repair follows a simple path. The target coloring itself
tells us where to go. Works for lists and edge matchings. -/

namespace Chase
open SimpleGraph Finset Function
variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- An occupied neighbor y with label b excludes the color ban x y b at x.
Ordinary lists use the identity. For correspondence coloring an edge uses
a permutation in one direction and its inverse in the other. -/
structure Board (V C : Type*) [Fintype V] where
  G : SimpleGraph V
  dec : DecidableRel G.Adj
  palette : V → Finset C
  ban : V → V → C → C
  symm : ∀ {x y a b}, G.Adj x y → ban x y b = a → ban y x a = b
  capacity : ∀ x, @SimpleGraph.degree V G x (by letI := dec; infer_instance) ≤ (palette x).card

attribute [instance] Board.dec
namespace Board
variable (B : Board V C)

def Valid (f : V → C) : Prop :=
  (∀ x, f x ∈ B.palette x) ∧ ∀ ⦃x y⦄, B.G.Adj x y → B.ban x y (f y) ≠ f x

def Hole (x : V) (f : V → C) : Prop :=
  (∀ u, u ≠ x → f u ∈ B.palette u) ∧
  ∀ ⦃u v⦄, u ≠ x → v ≠ x → B.G.Adj u v → B.ban u v (f v) ≠ f u

def Full (x : V) (f : V → C) : Prop :=
  B.palette x ⊆ (B.G.neighborFinset x).image fun y => B.ban x y (f y)

/-- A repair may touch only S, including its starting blank. -/
def Repair (S : Finset V) (x : V) (f g : V → C) : Prop :=
  x ∈ S ∧ B.Valid g ∧ ∀ z ∉ S, f z = g z

def Minimal (S : Finset V) (x : V) (f g : V → C) : Prop :=
  B.Repair S x f g ∧ ∀ T ⊂ S, ∀ h, ¬ B.Repair T x f h

/-- S is the exact set visited, in order from the blank x.
Deleting x at each step makes the path simple. Every intermediate
position is proper off its blank, and every placement agrees with g. -/
inductive Path (g : V → C) : Finset V → V → (V → C) → Prop
  | last {x f} (ok : B.Hole x f) (done : update f x (g x) = g) :
      Path g {x} x f
  | slide {S x y f} (ok : B.Hole x f) (mx : x ∈ S) (edge : B.G.Adj x y)
      (full : B.Full x f) (put : B.ban x y (f y) = g x)
      (rest : Path g (S.erase x) y (update f x (g x))) :
      Path g S x f

variable {B} {x y : V} {S : Finset V} {f g : V → C}

omit [DecidableEq C] in
theorem place (ok : B.Hole x f) {a : C} (ma : a ∈ B.palette x)
    (free : ∀ y, B.G.Adj x y → B.ban x y (f y) ≠ a) :
    B.Valid (update f x a) := by
  constructor
  · intro u
    by_cases e : u = x
    · subst u; rwa [update_self]
    rw [update_of_ne e]; exact ok.1 u e
  intro u v edge
  by_cases e : u = x
  · subst u; rw [update_self,update_of_ne edge.ne.symm]; exact free v edge
  rw [update_of_ne e]
  by_cases d : v = x
  · subst v; rw [update_self]; exact fun eq => free u edge.symm (B.symm edge eq)
  rw [update_of_ne d]; exact ok.2 e d edge

theorem slide (ok : B.Hole x f) (full : B.Full x f) (edge : B.G.Adj x y)
    (good : B.Valid g) (put : B.ban x y (f y) = g x) :
    B.Hole y (update f x (g x)) := by
  have inj : Set.InjOn (fun z => B.ban x z (f z)) (B.G.neighborFinset x) := by
    apply card_image_iff.mp
    apply le_antisymm card_image_le
    rw [B.G.card_neighborFinset_eq_degree]
    exact (B.capacity x).trans (card_le_card full)
  have unique (z) (e : B.G.Adj x z) (n : z ≠ y) : B.ban x z (f z) ≠ g x :=
    fun eq => n (inj ((B.G.mem_neighborFinset _ _).mpr e)
      ((B.G.mem_neighborFinset _ _).mpr edge) (eq.trans put.symm))
  constructor
  · intro u _
    by_cases e : u = x
    · subst u; rw [update_self]; exact good.1 _
    rw [update_of_ne e]; exact ok.1 u e
  intro u v nu nv e
  by_cases a : u = x
  · subst u; rw [update_self,update_of_ne e.ne.symm]; exact unique v e nv
  rw [update_of_ne a]
  by_cases b : v = x
  · subst v; rw [update_self]; exact fun eq => unique u e.symm nu (B.symm e eq)
  rw [update_of_ne b]; exact ok.2 a b e

/-- Every inclusion-minimal repair, with its own final colors, is a
sequence of forced transfers followed by one free placement. -/
theorem chase (ok : B.Hole x f) (m : B.Minimal S x f g) : B.Path g S x f := by
  induction S using Finset.strongInductionOn generalizing f x with
  | _ S ih =>
    obtain ⟨⟨mx,good,fix⟩,minim⟩ := m
    by_cases one : S = {x}
    · subst S
      apply Path.last ok
      ext z
      by_cases e : z = x
      · subst z; rw [update_self]
      rw [update_of_ne e]; exact fix z (by simpa)
    have full : B.Full x f := by
      intro a ma
      by_contra free
      have fresh : ∀ y, B.G.Adj x y → B.ban x y (f y) ≠ a :=
        fun y e eq => free (mem_image.mpr ⟨y,(B.G.mem_neighborFinset _ _).mpr e,eq⟩)
      have ss : ({x} : Finset V) ⊂ S :=
        ⟨singleton_subset_iff.mpr mx,fun s => one (Subset.antisymm s (singleton_subset_iff.mpr mx))⟩
      apply minim _ ss _ ⟨mem_singleton_self _,place ok ma fresh,?_⟩
      intro z mz
      rw [update_of_ne (show z ≠ x by simpa using mz)]
    obtain ⟨y,my,put⟩ := mem_image.mp (full (good.1 x))
    have e := (B.G.mem_neighborFinset _ _).mp my
    change B.ban x y (f y) = g x at put
    have inside : y ∈ S := by
      by_contra out
      exact good.2 e (by rwa [← fix _ out])
    refine .slide ok mx e full put (ih _ (erase_ssubset mx) (slide ok full e good put)
      ⟨⟨mem_erase.mpr ⟨e.ne.symm,inside⟩,good,?_⟩,?_⟩)
    · intro z mz
      by_cases zx : z = x
      · subst z; rw [update_self]
      rw [update_of_ne zx]; exact fix _ (fun t => mz (mem_erase.mpr ⟨zx,t⟩))
    intro T ss h r
    have sub : insert x T ⊆ S :=
      insert_subset mx (ss.1.trans (erase_subset _ _))
    have strict : insert x T ⊂ S := by
      refine ⟨sub,fun back => ss.2 ?_⟩
      intro z mz
      exact (mem_insert.mp (back (mem_erase.mp mz).2)).resolve_left (mem_erase.mp mz).1
    apply minim _ strict h ⟨mem_insert_self _ _,r.2.1,?_⟩
    intro z mz
    have ne : z ≠ x := by rintro rfl; simp at mz
    have p := r.2.2 z (fun a => mz (mem_insert_of_mem a))
    rwa [update_of_ne ne] at p

/-- Any allowed region that admits a repair already admits a simple
path repair inside it. No connectivity of the region is assumed. -/
theorem compress (ok : B.Hole x f) (r : B.Repair S x f g) :
    ∃ T ⊆ S, ∃ h, B.Repair T x f h ∧ B.Path h T x f := by
  classical
  let A := S.powerset.filter fun T => ∃ h, B.Repair T x f h
  have m : S ∈ A := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,_,r⟩
  obtain ⟨T,t,best⟩ := exists_min_image A card ⟨_,m⟩
  obtain ⟨sub,h,rh⟩ := mem_filter.mp t
  refine ⟨T,mem_powerset.mp sub,h,rh,chase ok ⟨rh,?_⟩⟩
  intro U lt h' sol
  exact (card_lt_card lt).not_ge (best U (mem_filter.mpr
    ⟨mem_powerset.mpr (lt.1.trans (mem_powerset.mp sub)),h',sol⟩))

#print axioms chase
#print axioms compress
end Board
end Chase
