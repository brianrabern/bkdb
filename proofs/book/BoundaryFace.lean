import BoundarySplitLeaves

/-! # One of any two vertices of a private triangle can be left free -/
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

structure Face (G : SimpleGraph V) [DecidableRel G.Adj] (H T : Finset V) : Prop where
  sub : T ⊆ H
  card : T.card = 3
  clique : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → G.Adj x y
  closed : ∀ x ∈ T, ∀ y ∈ H, G.Adj x y → y ∈ T

theorem Face.exchange (t : Face G H T) (col : FourOn G H c) (j : x ∈ T) (l : y ∈ T) :
    FourOn G H (c ∘ Equiv.swap x y) := by
  let σ := Equiv.swap x y
  have stay (v) (i : v ∈ T) : σ v ∈ T := by
    by_cases a : v = x
    · subst v; simpa [σ] using l
    by_cases b : v = y
    · subst v; simpa [σ] using j
    rwa [show σ v = v from Equiv.swap_apply_of_ne_of_ne a b]
  have off (v) (i : v ∉ T) : σ v = v := Equiv.swap_apply_of_ne_of_ne
    (by rintro rfl; exact i j) (by rintro rfl; exact i l)
  refine ⟨fun v i => col.bound (σ v) (if h : v ∈ T then t.sub (stay _ h) else by rwa [off _ h]),?_⟩
  intro v i w k e
  by_cases h : v ∈ T
  · have a := stay _ h
    have b := stay _ (t.closed _ h _ k e)
    exact col.valid _ (t.sub a) _ (t.sub b) (t.clique _ a _ b (σ.injective.ne e.ne))
  change c (σ v) ≠ c (σ w)
  rw [off v h,off w (fun n => h (t.closed _ n _ i e.symm))]
  exact col.valid _ i _ k e

/-- On this face, K a says that leaving a out suffices. -/
theorem face_switch (p : Piece G H P) (t : Face G H T)
    (cap : ∀ v ∈ T, degIn G P v ≤ 2) (targets : U ⊆ T) (many : 2 ≤ U.card)
    (col : FourOn G H c) (sol : ListCol G P (palette G H c)) :
    ∃ f, FourOn G H f ∧ (∀ v ∉ T, f v = c v) ∧ ∃ x ∈ U,
    ∀ d, FourOn G H d → (∀ v, v ≠ x → d v = f v) → ListCol G P (palette G H d) := by
  let K (a : ℕ) := ∀ d, FourOn G H d → (∀ v ∉ T, d v = c v) →
    (∀ v ∈ T, d v ≠ a) → ListCol G P (palette G H d)
  by_contra no
  have cert (f) (q : FourOn G H f) (off : ∀ v ∉ T, f v = c v)
      (good : ListCol G P (palette G H f)) :
      ∃ a < 4, (∀ v ∈ T, f v ≠ a) ∧ K a := by
    obtain ⟨a,k,g⟩ := Score.preserve_class p q.bound good
    have miss (v) (i : v ∈ T) : f v ≠ a := by
      intro e
      obtain ⟨x,j,n⟩ := exists_mem_ne many v
      apply no
      refine ⟨_,q,off,x,j,fun d r h => g d r.bound ?_⟩
      intro w _
      by_cases eq : w = x
      · subst w
        have l := t.clique _ (targets j) _ i n
        have b := q.valid _ (t.sub (targets j)) _ (t.sub i) l
        have s := r.valid _ (t.sub (targets j)) _ (t.sub i) l
        rw [h _ n.symm] at s
        rw [← e]
        exact iff_of_false b s
      rw [h _ eq]
    refine ⟨a,k,miss,fun d r h l => g d r.bound ?_⟩
    intro v _
    by_cases i : v ∈ T
    · exact iff_of_false (miss v i) (l v i)
    rw [off _ i,h _ i]
  obtain ⟨a,k,miss,first⟩ := cert c col (fun _ _ => rfl) sol
  have inj : Set.InjOn c ↑T := fun _ i _ j h =>
    by_contra fun n => col.valid _ (t.sub i) _ (t.sub j) (t.clique _ i _ j n) h
  obtain ⟨w,l,g⟩ := spare_lists_preserve (a := a) p col sol t.card.ge inj cap
  have r : FourOn G H (update c w a) :=
    repaint col k fun v i e => miss v (t.closed _ l _ i e)
  obtain ⟨b,_,m,second⟩ := cert _ r (fun _ h => update_of_ne (by rintro rfl; exact h l) ..) g
  obtain ⟨x,i⟩ := card_pos.mp (by omega : 0 < U.card)
  let σ := Equiv.swap x w
  have off (v) (h : v ∉ T) : σ v = v :=
    Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact h (targets i)) (by rintro rfl; exact h l)
  apply no
  refine ⟨_,t.exchange col (targets i) l,fun v h => congrArg c (off v h),x,i,?_⟩
  intro d q h
  have out (v) (u : v ∉ T) : d v = c v := (h v (by rintro rfl; exact u (targets i))).trans
    (congrArg c (off v u))
  have fixed (v) (j : v ∈ T) (n : v ≠ x) : d v ≠ a ∧ d v ≠ b := by
    have ne : σ v ≠ w := by
      intro eq
      exact n (σ.injective (eq.trans (by simp [σ])))
    have s : σ v ∈ T := by
      by_cases e : v = w
      · subst v; simpa [σ] using targets i
      rwa [show σ v = v from Equiv.swap_apply_of_ne_of_ne n e]
    have z := m _ s
    rw [update_of_ne ne] at z
    rw [h _ n]
    exact ⟨miss _ s,z⟩
  by_cases e : d x = a
  · apply second _ q out
    intro v j
    by_cases n : v = x
    · subst v
      have z := m _ l
      rwa [update_self,← e] at z
    exact (fixed _ j n).2
  apply first _ q out
  intro v j
  by_cases n : v = x
  · exact n.symm ▸ e
  exact (fixed _ j n).1

end ReturnTree
end ThreeEdges.Boundary
