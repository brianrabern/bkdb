import BoundaryFourPieces

/-! # The two choices at a join -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S L P Q R : Finset V} {x y z : V}
local notation "Hh" => hi G S
local notation "Ll" => lo G S

variable {A B U T H : Finset V} {v : V} {w : V → ℤ}
    {c d f : V → ℕ} {a b : ℕ}

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem smaller (h : FourOn G R c) (j : U ⊆ R) : FourOn G U c :=
  ⟨fun _ i => h.bound _ (j i),fun _ i _ k => h.valid _ (j i) _ (j k)⟩

/-- The unused choice always blocks the deleted piece. -/
theorem Sensitive.block (h : Sensitive G R P x) (sub : R ⊆ S)
    (l : P ⊆ Ll) (ne : P.Nonempty) (p : FourOn G R c)
    (i : x ∈ R \ P) (n : c x ≠ b) (q : FourOn G (R \ P) (update c x b)) :
    Level G (R \ P) P (update c x b) := by
  apply level_of_failure l ne (sdiff_subset.trans sub) disjoint_sdiff.symm q
  intro sol
  have k := h.pinned p i q sol (p.bound _ (mem_sdiff.mp i).1)
    (fun v _ d => by rw [update_of_ne d])
  exact n (by simpa using (k.mp rfl).symm)

theorem Level.unique_update (r : Responsive G P x) (i : x ∈ U)
    (p : FourOn G U (update c x b)) (h : Level G U P (update c x b))
    (g : Level G U P (update c x a)) : b = a := by
  by_contra n
  exact h.breaks r p i (by simpa using n) (by simpa using g)

/-- The two choices and the two remaining neighbours exhaust the palette. -/
theorem Sensitive.choices (h : Sensitive G R P x) (sub : R ⊆ S)
    (l : P ⊆ Ll) (ne : P.Nonempty) (p : FourOn G R c)
    (i : FreeAt G (R \ P) x) (r : Responsive G P x) :
    degIn G (R \ P) x = 2 ∧ ∃ b, Level G (R \ P) P (update c x b) ∧
      ∀ a : ℕ, a < 4 → (if c x = a then (1 : ℤ) else 0) + (if b = a then 1 else 0) +
        (∑ y ∈ anchors G (R \ P) x, if c y = a then 1 else 0) = 1 := by
  let U := R \ P
  let M := anchors G U x
  have u : FourOn G U c := smaller p sdiff_subset
  obtain ⟨b,n,q⟩ := spare u _ i.2
  have locked := h.block sub l ne p i.1 n q
  have ints : range 4 ⊆ insert (c x) (insert b (M.image c)) := by
    intro a m
    by_contra no
    simp only [mem_insert,not_or] at no
    have z := repaint (x := x) u (mem_range.mp m) (fun y k e eq =>
      no.2.2 (mem_image.mpr ⟨y,mem_anchors.mpr ⟨k,e⟩,eq⟩))
    exact no.2.1 (Level.unique_update r i.1 q locked
      (h.block sub l ne p i.1 (Ne.symm no.1) z)).symm
  have sz : M.card = 2 := by
    have j := (card_le_card ints).trans (card_insert_le ..)
    have k := card_insert_le b (M.image c)
    have t : M.card ≤ 2 := i.2
    rw [card_range] at j
    have := card_image_le (s := M) (f := c)
    omega
  have inj : Set.InjOn c ↑M := by
    have j := (card_le_card ints).trans (card_insert_le ..)
    have k := card_insert_le b (M.image c)
    rw [card_range] at j
    exact card_image_iff.mp (le_antisymm card_image_le (by omega))
  have nb : b ∉ M.image c := by
    intro m
    obtain ⟨y,j,rfl⟩ := mem_image.mp m
    obtain ⟨k,e⟩ := mem_anchors.mp j
    exact q.valid _ i.1 _ k e (by rw [update_self,update_of_ne e.ne.symm])
  have nc : c x ∉ M.image c := by
    intro m
    obtain ⟨y,j,e⟩ := mem_image.mp m
    exact u.valid _ i.1 _ (mem_anchors.mp j).1 (mem_anchors.mp j).2 e.symm
  refine ⟨sz,b,locked,fun a k => ?_⟩
  rw [← sum_image inj (f := fun j => if j = a then (1 : ℤ) else 0)]
  have m := ints (mem_range.mpr k)
  simp only [mem_insert] at m
  rcases m with e|e|g
  · subst a; simp [nc,n.symm]
  · subst a; simp [nb,n]
  simp [g,show c x ≠ a by rintro rfl; contradiction,show b ≠ a by rintro rfl; contradiction]

#print axioms Sensitive.choices
end ThreeEdges.Boundary
