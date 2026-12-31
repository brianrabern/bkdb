import BoundaryTripleMove

/-! # One of three individually fatal changes uses a private colour -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S L P Q R : Finset V} {x y z : V}
local notation "Hh" => hi G S
local notation "Ll" => lo G S

variable {A B U T H : Finset V} {v : V} {w : V → ℤ}
    {c d f : V → ℕ} {a b : ℕ}

theorem no_same_swap (p : Piece G R P) (hc : ∀ x ∈ R, c x < 4)
    (sol : ListCol G P (palette G R c)) (s : T.card = 3) (sub : T ⊆ R)
    (hd : ∀ x ∈ T, d x < 4)
    (bad : ∀ x ∈ T, ¬ListCol G P (palette G R (update c x (d x))))
    (same : ∀ x ∈ T, d x = Equiv.swap a b (c x)) : False := by
  let u := fun x => if x ∈ R then c x else 0
  let g (i : ↥T) := update u i.val (d i.val)
  have bounded (i : ↥T) (y) : g i y ∈ range 4 := by
    by_cases e : y = i.val
    · subst y; simpa [g] using hd _ i.property
    rw [show g i y = u y from update_of_ne e _ _,mem_range]
    unfold u
    split
    · exact hc _ ‹_›
    decide
  have fail (i : ↥T) : ¬ListCol G P (leftOver (range 4) (anchors G R) (g i)) := by
    have eq : leftOver (range 4) (anchors G R) (g i) = palette G R (update c i.val (d i.val)) := by
      funext v
      unfold leftOver palette
      congr 1
      apply image_congr
      intro y j
      by_cases e : y = i.val
      · subst y; simp [g]
      simp [g,update_of_ne e,u,(mem_anchors.mp j).1]
    rw [eq]
    exact bad _ i.property
  have close (i : ↥T) (y) : g i y = u y ∨ g i y = Equiv.swap a b (u y) := by
    by_cases h : y = i.val
    · subst y
      right
      simp [g,same _ i.property,u,sub i.property]
    exact .inl (update_of_ne h _ _)
  have keep (x y : V) : ∃ i : ↥T, g i x = u x ∧ g i y = u y := by
    obtain ⟨z,j,k⟩ := not_subset.mp (show ¬T ⊆ {x,y} by
      intro h
      have t := (card_le_card h).trans (card_insert_le ..)
      rw [card_singleton,s] at t
      omega)
    simp only [mem_insert,mem_singleton,not_or] at k
    exact ⟨⟨z,j⟩,update_of_ne (Ne.symm k.1) _ _,update_of_ne (Ne.symm k.2) _ _⟩
  have inv : Involutive (Equiv.swap a b) := fun x => by simp
  have n := pairwise (decompose p.conn p.ne) p.ne inv _ _ _ _ p.cap bounded fail close keep
  have eq : leftOver (range 4) (anchors G R) u = palette G R c := by
    funext v
    unfold leftOver palette
    congr 1
    exact image_congr fun _ j => ite_eq_left (mem_anchors.mp j).1
  exact n (eq.symm ▸ sol)

theorem private_value (s : T.card = 3) (f : V → ℕ) (n : ¬∃ a, ∀ x ∈ T, f x = a) :
    ∃ x ∈ T, ∀ y ∈ T, y ≠ x → f y ≠ f x := by
  obtain ⟨i,j,k,_,_,_,rfl⟩ := card_eq_three.mp s
  simp only [mem_insert,mem_singleton] at n ⊢
  by_cases e : f i = f j
  · refine ⟨k,by simp,?_⟩
    have h : f i ≠ f k := fun g => n ⟨f i,by grind⟩
    grind
  by_cases h : f i = f k
  · exact ⟨j,by simp,by grind⟩
  exact ⟨i,by simp,by grind⟩

theorem private_colour (p : Piece G R P) (hc : ∀ x ∈ R, c x < 4)
    (sol : ListCol G P (palette G R c)) (s : T.card = 3) (sub : T ⊆ R)
    (hd : ∀ x ∈ T, d x < 4) (diff : ∀ x ∈ T, c x ≠ d x)
    (bad : ∀ x ∈ T, ¬ListCol G P (palette G R (update c x (d x)))) :
    ListCol G P (palette G R (together T c d)) ∧
      ∃ b < 4, ∃ x ∈ T, Uses c d x b ∧ ∀ y ∈ T, y ≠ x → ¬Uses c d y b := by
  obtain ⟨good,a,_,hit⟩ := Score.three_moves p hc sol s hd bad
  let q (x) := if c x = a then d x else c x
  have cases' (x) (i : x ∈ T) : (c x = a ∧ d x = q x) ∨ (c x = q x ∧ d x = a) := by
    rcases hit x i with g|g
    · exact .inl ⟨g,(ite_eq_left g).symm⟩
    exact .inr ⟨(ite_eq_right (g ▸ diff x i : c x ≠ a)).symm,g⟩
  have n : ¬∃ b, ∀ x ∈ T, q x = b := by
    rintro ⟨b,e⟩
    apply no_same_swap (a := a) (b := b) p hc sol s sub hd bad
    intro x m
    rcases cases' x m with h|h <;> simp [h.1,h.2,e _ m]
  obtain ⟨x,i,h⟩ := private_value s q n
  have l := hc x (sub i)
  have k := hd _ i
  have z := diff _ i
  have g := cases' x i
  refine ⟨good,q x,by grind,x,i,by unfold Uses; grind,?_⟩
  intro y j e
  have := cases' _ j
  have := h _ j e
  unfold Uses
  grind

end ThreeEdges.Boundary
