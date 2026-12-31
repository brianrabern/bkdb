import BoundaryJoint

/-! # Three independent arrivals force a cut inside the terminal class -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S L P Q R : Finset V} {x y z : V}
local notation "Hh" => hi G S
local notation "Ll" => lo G S

variable {A B U T H : Finset V} {v : V} {w : V → ℤ}
    {c d f : V → ℕ} {a b : ℕ}

namespace Projection
variable {C B : Finset (Finset V)}

noncomputable def internalCut (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (C B : Finset (Finset V)) :=
  (hi G S).filter fun x => ∃ U ∈ B, ∃ W ∈ C, W ∉ B ∧ Passage G S U W x

theorem internal_nonempty (t : Terminal G S C) (k : B ⊂ C) (i : D ∈ B) :
    (internalCut G S C B).Nonempty := by
  by_contra no
  have h (W) (r : CanReach G S D W) : W ∈ B := by
    induction r with
    | refl => exact i
    | @tail U W _ step m =>
      have j := t.closed _ (k.1 m) _ step
      obtain ⟨x,e,_⟩ := step
      by_contra n
      exact no ⟨x,mem_filter.mpr ⟨(mem_filter.mp e.port).1,U,m,W,j,n,e⟩⟩
  exact k.2 (fun _ j => h _ (t.paths _ (k.1 i) _ j))

theorem terminal_joint (crit : CriticalOn G S) (deg : ∀ v ∈ S, degIn G S v ≤ 5)
    (tri : ∀ v ∈ Hh, degIn G Hh v = 2) (t : Terminal G S C) (j : P ∉ C)
    (size : T.card = 3) (ind : ∀ i ∈ T, ∀ j ∈ T, ¬G.Adj i j)
    (send : ∀ y ∈ T, ∃ D ∈ C, Passage G S D P y) :
    ∃ y ∈ T, ∃ D ∈ C, Passage G S D P y ∧ ∃ B ⊂ C, D ∈ B ∧
      Signal G S B y ∧ (internalCut G S C B).Nonempty ∧ (internalCut G S C B).card ≤ 2 ∧
      ∀ x ∈ internalCut G S C B, G.Adj x y ∧ ∀ w, Law G S B w → w x = w y := by
  obtain ⟨y,m,D,i,e,_,B,k,l,s,g⟩ :=
    forced_cut crit (fun v a => (tri v a).le) t.members j size ind (fun y h => by
      obtain ⟨D,i,f⟩ := send y h
      exact ⟨D,i,f,(t.cross deg tri i j f).2.2⟩)
  have same (x) (a : x ∈ internalCut G S C B) :
      G.Adj x y ∧ ∀ w, Law G S B w → w x = w y := by
    obtain ⟨_,U,u,W,h,n,f⟩ := mem_filter.mp a
    have r := f.both crit deg tri (t.paths _ (k.1 u) _ h) (t.paths _ h _ (k.1 u))
    exact g U u W h n x f r.second
  refine ⟨y,m,D,i,e,B,k,l,s,internal_nonempty t k l,?_,same⟩
  have sub : internalCut G S C B ⊆ anchors G Hh y := fun _ a =>
    mem_anchors.mpr ⟨(mem_filter.mp a).1,(same _ a).1.symm⟩
  exact (card_le_card sub).trans (tri _ (mem_filter.mp e.port).1).le

#print axioms terminal_joint
end Projection
end ThreeEdges.Boundary
