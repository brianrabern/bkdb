import BoundaryMajority

/-! # A common Kempe graph after erasing connected pieces -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S L P Q R : Finset V} {x y z : V}
variable {c d : V → ℕ} {a b : ℕ}

namespace Links

/-- For each pair, keep at most one equality of switch bits, between
two boundary vertices of the relevant colours. Equal ends mean no link. -/
def Ends (G : SimpleGraph V) [DecidableRel G.Adj] (R P : Finset V)
    (c : V → ℕ) (a b : ℕ) (x y : V) :=
  x = y ∨ (touches P (anchors G R) x ∧ (c x = a ∨ c x = b)) ∧
          (touches P (anchors G R) y ∧ (c y = a ∨ c y = b))

theorem one (p : Piece G R P) (hc : ∀ v ∈ R, c v < 4)
    (sol : ListCol G P (palette G R c)) (i : a < 4) (j : b < 4) :
    ∃ x y, Ends G R P c a b x y ∧ ∀ s : V → Bool, s x = s y →
      ListCol G P (palette G R (shift (Equiv.swap a b) c s)) := by
  let τ := Equiv.swap a b
  let u := fun v => if v ∈ R then c v else 0
  have inv : Involutive τ := fun v => by simp [τ]
  have closed (m) (h : m ∈ range 4) : τ m ∈ range 4 := by
    simp only [τ,Equiv.swap_apply_def,mem_range] at *
    split_ifs <;> assumption
  have col (v) : u v ∈ range 4 := by
    unfold u
    split
    · exact mem_range.mpr (hc _ ‹_›)
    decide
  have good : ListCol G P (leftOver (range 4) (anchors G R) u) := by
    have e : leftOver (range 4) (anchors G R) u = palette G R c := by
      funext w
      unfold leftOver palette
      congr 1
      exact image_congr fun _ n => ite_eq_left (mem_anchors.mp n).1
    rwa [e]
  have eq (s : V → Bool) :
      leftOver (range 4) (anchors G R) (shift τ u s) = palette G R (shift τ c s) := by
    funext w
    unfold leftOver palette
    congr 1
    apply image_congr
    intro z n
    simp [shift,u,(mem_anchors.mp n).1]
  have inert (s : V → Bool) (v : V) (h : ¬(c v = a ∨ c v = b)) (t : Bool) :
      shift τ c (update s v t) = shift τ c s := by
    funext z
    by_cases e : z = v
    · subst z
      simp [shift,τ,Equiv.swap_apply_of_ne_of_ne (not_or.mp h).1 (not_or.mp h).2]
    simp [shift,e]
  rcases protect (decompose p.conn p.ne) p.ne inv closed p.cap col good with h|⟨x,y,m,n,k,h⟩
  · obtain ⟨v,_⟩ := p.ne
    exact ⟨v,v,.inl rfl,fun s _ => eq s ▸ h s⟩
  have works (s : V → Bool) (e : s x = s y) :
      ListCol G P (palette G R (shift τ c s)) := by rw [← eq]; exact h _ e
  by_cases r : c x = a ∨ c x = b
  · by_cases t : c y = a ∨ c y = b
    · exact ⟨x,y,.inr ⟨⟨m,r⟩,n,t⟩,works⟩
    refine ⟨x,x,.inl rfl,fun s _ => ?_⟩
    simpa only [inert s y t] using works (update s y (s x)) (by simp [k])
  refine ⟨y,y,.inl rfl,fun s _ => ?_⟩
  simpa only [inert s x r] using works (update s x (s y)) (by simp [k.symm])

end Links
end ThreeEdges.Boundary
