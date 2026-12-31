import EraseLink

/-! # A common Kempe graph after erasing connected pieces -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S L P Q R : Finset V} {x y z : V}
variable {c d : V → ℕ} {a b : ℕ}

namespace Links

open Relation
variable {t : Finset V → ℕ} {u v : Finset V → V}

def Step (G : SimpleGraph V) (R D : Finset V) (c : V → ℕ) (t : Finset V → ℕ)
    (a b : ℕ) (u v : Finset V → V) (x y : V) :=
  (x ∈ R ∧ y ∈ R ∧ G.Adj x y ∧ ((c x = a ∧ c y = b) ∨ (c x = b ∧ c y = a))) ∨
  ∃ C, Component G D C ∧ (t C = a ∨ t C = b) ∧ u C ≠ v C ∧
    ((x = u C ∧ y = v C) ∨ (x = v C ∧ y = u C))

theorem certificates (col : FourOn G S c) (sub : D ⊆ S) (cap : ∀ z ∈ D, degIn G S z ≤ 4) :
    (∀ C, Component G D C → Piece G (S \ D) C) ∧
    (∀ C, Component G D C → ListCol G C (palette G (S \ D) c)) ∧
    (∀ z ∈ S \ D, c z < 4) ∧
    ∃ t : Finset V → ℕ, (∀ C, Component G D C → t C < 4) ∧
      ∀ C, Component G D C → ∀ d : V → ℕ, (∀ z ∈ S \ D, d z < 4) →
        (∀ z ∈ S \ D, c z = t C ↔ d z = t C) → ListCol G C (palette G (S \ D) d) := by
  have pc (C) (p : Component G D C) : Piece G (S \ D) C := by
    refine ⟨p.nonempty,p.conn,fun z h => ?_⟩
    change degIn G C z + degIn G (S \ D) z ≤ _
    rw [p.degree h,← degIn_union (G := G) (disjoint_sdiff (s := D) (t := S)),
      union_sdiff_of_subset sub,card_range]
    exact cap _ (p.sub h)
  have sol (C) (p : Component G D C) : ListCol G C (palette G (S \ D) c) := by
    have inc := p.sub.trans sub
    refine ⟨c,fun z h => mem_sdiff.mpr ⟨mem_range.mpr (col.bound _ (inc h)),?_⟩,
      fun _ h _ j => col.valid _ (inc h) _ (inc j)⟩
    intro n
    obtain ⟨w,k,e⟩ := mem_image.mp n
    obtain ⟨m,l⟩ := mem_anchors.mp k
    exact col.valid _ (inc h) _ (mem_sdiff.mp m).1 l e.symm
  have hc (z) (h : z ∈ S \ D) := col.bound _ (mem_sdiff.mp h).1
  choose! t small keep using fun C p => Score.preserve_class (pc C p) hc (sol C p)
  exact ⟨pc,sol,hc,t,small,keep⟩

theorem simultaneous [Nonempty V] (col : FourOn G S c) (sub : D ⊆ S)
    (cap : ∀ z ∈ D, degIn G S z ≤ 4) :
    ∃ t : Finset V → ℕ, (∀ C, Component G D C → t C < 4) ∧
      ∀ a < 4, ∀ b < 4, ∃ u v : Finset V → V,
        (∀ C, Component G D C → Ends G (S \ D) C c a b (u C) (v C)) ∧
        ∀ s : V → Bool, (∀ x y, Step G (S \ D) D c t a b u v x y → s x = s y) →
          ∃ f, FourOn G S f ∧ ∀ z ∈ S \ D, f z = shift (Equiv.swap a b) c s z := by
  obtain ⟨pc,sol,hc,t,small,keep⟩ := certificates col sub cap
  refine ⟨t,small,fun a i b j => ?_⟩
  choose! u v ends ok using fun C p => one (pc C p) hc (sol C p) i j
  refine ⟨u,v,ends,fun s eq => ?_⟩
  let d := shift (Equiv.swap a b) c s
  have bd (z) (h : z ∈ S \ D) : d z < 4 := by
    have q := hc z h
    simp only [d,shift,Equiv.swap_apply_def]
    split_ifs <;> assumption
  have paint : FourOn G (S \ D) d := by
    refine ⟨bd,fun x m y n e => ?_⟩
    have ne := col.valid x (mem_sdiff.mp m).1 y (mem_sdiff.mp n).1 e
    have h (k : (c x = a ∧ c y = b) ∨ (c x = b ∧ c y = a)) :=
      eq x y (.inl ⟨m,n,e,k⟩)
    simp only [d,shift,Equiv.swap_apply_def]
    grind
  apply finish_piece paint
  apply list_components
  intro C p
  by_cases h : t C = a ∨ t C = b
  · apply ok C p s
    by_cases e : u C = v C
    · rw [e]
    exact eq _ _ (.inr ⟨C,p,h,e,.inl ⟨rfl,rfl⟩⟩)
  apply keep C p d bd
  intro z _
  simp only [d,shift,Equiv.swap_apply_def]
  grind

end Links
end ThreeEdges.Boundary
