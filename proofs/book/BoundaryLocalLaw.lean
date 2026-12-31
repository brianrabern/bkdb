import BoundaryArrivals

/-! # Keeping track of the support of a projected law -/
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

open Projection

def Inside (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (B : Finset (Finset V)) (x : V) :=
  ∃ U ∈ B, ∃ W ∈ B, Passage G S U W x

def LocalLaw (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (B : Finset (Finset V)) (w : V → ℤ) :=
  Law G S B w ∧ ∀ v, w v ≠ 0 →
    (∃ U ∈ B, ∃ t ∈ U, G.Adj t v) ∨ ∃ x, Inside G S B x ∧ G.Adj x v

theorem local_start (crit : CriticalOn G S) (p : Component G Ll D) (r : Responsive G D y) :
    ∃ w, LocalLaw G S {D} w ∧ w y ≠ 0 := by
  obtain ⟨w,b,n⟩ := r
  have eq : outside S {D} = S \ D := by simp [outside]
  refine ⟨weight G D w,⟨⟨eq.symm ▸ exterior crit p.sub p.nonempty b,?_⟩,?_⟩,n⟩
  · intro v m rest
    rw [eq] at rest
    exact sum_eq_zero fun u j => ite_eq_right fun e => (mem_sdiff.mp rest).2 (p.closed _ j _ m e)
  intro v h
  left
  refine ⟨D,mem_singleton_self _,?_⟩
  by_contra! no
  exact h (sum_eq_zero fun _ k => ite_eq_right (no _ k))

theorem local_step (law : LocalLaw G S B w) (all : ∀ U ∈ B, Component G Ll U)
    (two : ∀ v ∈ Hh, degIn G Hh v ≤ 2) (i : U ∈ B) (j : W ∉ B)
    (e : Passage G S U W x) (r : Responsive G W x)
    (skip : x ≠ y) (change : w y ≠ if G.Adj x y then w x else 0) (off : ∀ v ∈ W, ¬G.Adj v y) :
    ∃ f, LocalLaw G S (insert W B) f ∧ f y ≠ 0 := by
  obtain ⟨f,h,z,n,t⟩ := grow_support law.1.1 law.1.2 all two i j e r skip change off
  refine ⟨f,⟨⟨h,z⟩,?_⟩,n⟩
  intro v m
  by_cases l : w v = 0
  · by_cases adj : G.Adj x v
    · exact .inr ⟨x,⟨U,mem_insert_of_mem i,W,mem_insert_self ..,e⟩,adj⟩
    left
    refine ⟨W,mem_insert_self ..,?_⟩
    by_contra! no
    exact m (t v l adj no)
  rcases law.2 v l with ⟨A,a,d⟩|⟨u,⟨A,a,D,k,g⟩,adj⟩
  · exact .inl ⟨A,mem_insert_of_mem a,d⟩
  exact .inr ⟨u,⟨A,mem_insert_of_mem a,D,mem_insert_of_mem k,g⟩,adj⟩

def Locked (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (C B : Finset (Finset V)) (y : V) :=
  ∀ U ∈ B, ∀ W ∈ C, W ∉ B → ∀ x, Passage G S U W x → Responsive G W x →
    G.Adj x y ∧ ∀ w, LocalLaw G S B w → w x = w y

def MaximalAt (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (C B : Finset (Finset V)) (y : V) :=
  ∀ E ⊆ C, B ⊆ E → ∀ w, LocalLaw G S E w → w y ≠ 0 → E.card ≤ B.card

theorem local_maximal (crit : CriticalOn G S) (two : ∀ v ∈ Hh, degIn G Hh v ≤ 2)
    (all : ∀ U ∈ C, Component G Ll U) (j : P ∉ C)
    (e : Passage G S D P y) (r : Responsive G D y) (i : D ∈ C)
    : ∃ B ⊆ C, D ∈ B ∧ (∃ w, LocalLaw G S B w ∧ w y ≠ 0) ∧ Locked G S C B y ∧ MaximalAt G S C B y := by
  let A := C.powerset.filter fun B => D ∈ B ∧ (∃ w, LocalLaw G S B w ∧ w y ≠ 0)
  obtain ⟨B,m,h⟩ := exists_max_image A Finset.card ⟨{D},mem_filter.mpr
    ⟨mem_powerset.mpr (singleton_subset_iff.mpr i),mem_singleton_self _,local_start crit e.left r⟩⟩
  obtain ⟨k,u,s⟩ := mem_filter.mp m
  have sub := mem_powerset.mp k
  refine ⟨B,sub,u,s,?_,fun E k l w g n =>
    h _ (mem_filter.mpr ⟨mem_powerset.mpr k,l u,w,g,n⟩)⟩
  intro U a W b n x f t
  have off (v) (l : v ∈ W) : ¬G.Adj v y := by
    intro adj
    have w := all W b
    rcases e.cover _ (w.sub l) adj.symm with d|p
    · exact n ((w.unique e.left l d).symm ▸ u)
    exact j ((w.unique e.right l p) ▸ b)
  have skip : x ≠ y := by
    obtain ⟨v,l,q⟩ := degIn_pos_iff.mp (mem_filter.mp f.other).2
    rintro rfl
    exact off _ l q.symm
  have forced (w) (law : LocalLaw G S B w) : w y = if G.Adj x y then w x else 0 := by
    by_contra neq
    have sig := local_step law (fun _ k => all _ (sub k)) two a n f t skip neq off
    have le := h (insert W B) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset b sub),
      mem_insert_of_mem u,sig⟩)
    rw [card_insert_of_notMem n] at le
    omega
  have adj : G.Adj x y := by
    obtain ⟨w,g,v⟩ := s
    by_contra no
    exact v ((forced w g).trans (ite_eq_right no))
  exact ⟨adj,fun w l => by simpa [adj] using (forced w l).symm⟩

end ReturnTree
end ThreeEdges.Boundary
