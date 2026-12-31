import BoundaryAcross

/-! # An end whose complement has a spanning tree -/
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

theorem Tree.joined (t : Tree G S D C L) (two : ∀ x ∈ Hh, degIn G Hh x ≤ 2) :
    Joined G S C := by
  induction t with
  | root =>
    intro _ _ _ _ Q i q M j
    rwa [mem_singleton.mp j,← mem_singleton.mp i]
  | add _ i _ e h => exact h.insert_link two i e

structure EndTree (G : SimpleGraph V) [DecidableRel G.Adj] (S D L : Finset V)
    (C : Finset (Finset V)) : Prop where
  mem : D ∈ C
  root : ∃ U, Tree G S U (C.erase D) L
  some : (endsIn G S C D).Nonempty

theorem end_tree (t : Terminal G S C) (m : Core G S) (tri : ∀ v ∈ Hh, degIn G Hh v = 2)
    (s : 1 < C.card) : ∃ D L, EndTree G S D L C := by
  obtain ⟨A,a⟩ := t.some
  let O := C.powerset.filter fun B => B ⊂ C ∧ ∃ L, Tree G S A B L
  have sing := singleton_subset_iff.mpr a
  have sm : ({A} : Finset (Finset V)) ⊂ C :=
    ⟨sing,fun h => s.not_ge (by simpa using card_le_card h)⟩
  obtain ⟨B,i,k⟩ := exists_max_image O card
    ⟨{A},mem_filter.mpr ⟨mem_powerset.mpr sing,sm,_,.root (t.members A a)⟩⟩
  obtain ⟨_,l,L,p⟩ := mem_filter.mp i
  obtain ⟨x,j⟩ := internal_nonempty t l p.mem
  obtain ⟨h,U,u,D,d,n,e⟩ := mem_filter.mp j
  have q := e.both m.crit m.degree tri (t.paths _ (l.1 u) _ d) (t.paths _ d _ (l.1 u))
  have sub := insert_subset d l.1
  have eq : C ⊆ insert D B := by
    by_contra g
    have z := k (insert D B) (mem_filter.mpr ⟨mem_powerset.mpr sub,⟨sub,g⟩,_,p.add u n q⟩)
    rw [card_insert_of_notMem n] at z
    omega
  have eq' : C.erase D = B := by rw [Subset.antisymm eq sub,erase_insert n]
  exact ⟨D,L,d,⟨A,eq'.symm ▸ p⟩,x,mem_filter.mpr ⟨h,U,l.1 u,q.rev⟩⟩

theorem EndTree.grow (r : EndTree G S D L C) (i : x ∈ endsIn G S C D) :
    Tree G S D C (insert x L) := by
  obtain ⟨U,t⟩ := r.root
  obtain ⟨_,W,j,e⟩ := mem_filter.mp i
  have h := (t.reroot (mem_erase.mpr ⟨e.ne.symm,j⟩)).prepend (notMem_erase _ _) e.rev
  rwa [insert_erase r.mem] at h

theorem EndTree.back (r : EndTree G S D L C) (two : ∀ x ∈ Hh, degIn G Hh x ≤ 2)
    (i : x ∈ endsIn G S C D) (j : y ∈ endsIn G S C D) : Back G S D x y := by
  obtain ⟨_,t⟩ := r.root
  obtain ⟨_,U,u,e⟩ := mem_filter.mp i
  obtain ⟨_,W,k,f⟩ := mem_filter.mp j
  intro z h adj
  rcases e.cover _ h adj with l|l
  · exact ⟨D,.start,l⟩
  exact ⟨U,t.joined two D e.left (notMem_erase _ _) y W (mem_erase.mpr ⟨f.ne.symm,k⟩)
    (f.step two .start (.inl rfl)) U (mem_erase.mpr ⟨e.ne.symm,u⟩),l⟩

theorem EndTree.off (r : EndTree G S D L C) (d : Component G Ll D) (i : x ∈ ports G Hh D) :
    x ∉ L := by
  obtain ⟨_,t⟩ := r.root
  exact t.misses d (notMem_erase _ _) i

end ReturnTree
end ThreeEdges.Boundary
