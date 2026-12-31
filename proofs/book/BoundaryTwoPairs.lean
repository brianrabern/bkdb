import BoundarySameSwap

/-! # A simultaneous change on opposite sides of a pairing -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S L P Q R : Finset V} {x y z : V}
local notation "Hh" => hi G S
local notation "Ll" => lo G S

variable {A B U T H : Finset V} {v : V} {w : V → ℤ}
    {c d f : V → ℕ} {a b : ℕ}

namespace ReturnTree
variable {C B : Finset (Finset V)}

open Projection ThreeEdges.Cut
variable {I J W : Finset V}

variable {M : V → Finset V} {X : Finset V}

structure TrialsAt (G : SimpleGraph V) [DecidableRel G.Adj] (H P T X : Finset V)
    (M : V → Finset V) (c : V → ℕ) : Prop where
  some : X.Nonempty
  piece : Piece G H P
  col : FourOn G H c
  sol : ListCol G P (palette G H c)
  sub : T ⊆ H
  proper : ∀ x ∈ X, FourOn G (M x) c
  keep : ∀ x ∈ X, T ⊆ M x
  twins : ∀ x ∈ X, ∀ u ∈ T, ∀ v ∈ T, G.Adj u v → ∀ z ∈ M x, u ≠ z → G.Adj v z → G.Adj u z
  tryOne : ∀ x ∈ X, ∀ u ∈ T, ∃ a, c u ≠ a ∧ FourOn G (M x) (update c u a) ∧
    ¬ListCol G P (palette G H (update c u a))

theorem TrialsAt.common (t : TrialsAt G H P T X M c)
    (mates : ∀ i ∈ T, ∃ k ∈ T, G.Adj i k) :
    ∃ a < 4, (∀ d : V → ℕ, (∀ x ∈ H, d x < 4) → (∀ x ∈ H, c x = a ↔ d x = a) →
      ListCol G P (palette G H d)) ∧
    ∀ y ∈ T, c y ≠ a ∧ ¬ListCol G P (palette G H (update c y a)) ∧
      ∀ x ∈ X, FourOn G (M x) (update c y a) := by
  obtain ⟨a,k,g⟩ := Score.preserve_class t.piece t.col.bound t.sol
  have use (x) (i : x ∈ X) (y) (j : y ∈ T) :
      ∃ b, c y ≠ b ∧ FourOn G (M x) (update c y b) ∧
        ¬ListCol G P (palette G H (update c y b)) ∧ (c y = a ∨ b = a) := by
    obtain ⟨b,n,p,f⟩ := t.tryOne _ i _ j
    refine ⟨b,n,p,f,?_⟩
    by_contra! h
    apply f
    apply g
    · intro v m
      by_cases e : v = y
      · subst v; exact p.bound _ (t.keep x i j)
      rw [update_of_ne e]; exact t.col.bound _ m
    intro v _
    by_cases e : v = y
    · subst v; simp [h.1,h.2]
    rw [update_of_ne e]
  obtain ⟨v,l⟩ := t.some
  have off (y) (j : y ∈ T) : c y ≠ a := by
    obtain ⟨z,m,e⟩ := mates _ j
    obtain ⟨b,_,p,_,h⟩ := use v l _ m
    have r := (t.proper v l).valid _ (t.keep v l j) _ (t.keep v l m) e
    have s := p.valid _ (t.keep v l j) _ (t.keep v l m) e
    rw [update_of_ne e.ne,update_self] at s
    grind
  refine ⟨a,k,g,fun y j => ⟨off _ j,?_,?_⟩⟩
  · obtain ⟨b,_,_,h,q⟩ := use v l _ j
    rwa [← q.resolve_left (off _ j)]
  intro x i
  obtain ⟨b,_,p,_,q⟩ := use x i _ j
  rwa [← q.resolve_left (off _ j)]

theorem TrialsAt.swap_ok (t : TrialsAt G H P T X M c) (i : x ∈ X)
    (l : y ∈ T) (r : z ∈ T) (e : G.Adj y z) :
    FourOn G (M x) (c ∘ Equiv.swap y z) := by
  let σ := Equiv.swap y z
  have p := t.proper x i
  have mem (v) (m : v ∈ M x) : σ v ∈ M x := by
    by_cases b : v = y
    · subst v; simpa [σ] using t.keep x i r
    by_cases g : v = z
    · subst v; simpa [σ] using t.keep x i l
    rwa [show σ v = v from Equiv.swap_apply_of_ne_of_ne b g]
  refine ⟨fun _ m => p.bound _ (mem _ m),fun v m w n edge =>
    p.valid _ (mem _ m) _ (mem _ n) ?_⟩
  have row (u) (j : u ∈ M x) (b : u ≠ y) (g : u ≠ z) (d) (a' : G.Adj d u) : G.Adj (σ d) u := by
    by_cases h : d = y
    · subst d; simpa [σ] using t.twins x i _ r _ l e.symm u j g.symm a'
    by_cases h' : d = z
    · subst d; simpa [σ] using t.twins x i _ l _ r e u j b.symm a'
    rwa [show σ d = d from Equiv.swap_apply_of_ne_of_ne h h']
  by_cases a : v = y ∨ v = z
  · by_cases b : w = y ∨ w = z
    · rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> simp_all [σ,adj_comm]
    rw [show σ w = w from Equiv.swap_apply_of_ne_of_ne (not_or.mp b).1 (not_or.mp b).2]
    exact row _ n (not_or.mp b).1 (not_or.mp b).2 _ edge
  rw [show σ v = v from Equiv.swap_apply_of_ne_of_ne (not_or.mp a).1 (not_or.mp a).2]
  exact (row _ m (not_or.mp a).1 (not_or.mp a).2 _ edge.symm).symm

end ReturnTree
end ThreeEdges.Boundary
