import EdgeRepair

/-! # Independent Kempe changes on both pairs of a four-colouring -/
namespace ThreeEdges.Palette
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {E A D B : Finset V} {c : V → ℕ}

/-- Pair the palette in any of the three ways. -/
structure Pairing where
  flip : ℕ → ℕ
  bound : ∀ a, a < 4 → flip a < 4
  other : ∀ a, a < 4 → flip a ≠ a
  twice : ∀ a, a < 4 → flip (flip a) = a

namespace Pairing
variable (p : Pairing)
def allows (c : V → ℕ) (v : V) (a : ℕ) := a = c v ∨ a = p.flip (c v)

/-- B is a union of components of the two bichromatic graphs. -/
def Free (G : SimpleGraph V) (E : Finset V) (c : V → ℕ) (B : Finset V) :=
  B ⊆ E ∧ ∀ i ∈ B, ∀ j ∈ E, G.Adj i j → p.flip (c i) = c j → j ∈ B

omit [DecidableRel G.Adj] in
theorem turn (pc : Paint G E 4 c) (free : p.Free G E c B) :
    Turn G 4 E (p.allows c) B := by
  classical
  refine ⟨free.1,?_⟩
  intro d h k
  let f := fun i => if i ∈ B then p.flip (d i) else d i
  have diff (i) (ie : i ∈ E) : f i ≠ d i ↔ i ∈ B := by
    by_cases b : i ∈ B
    · simp [f,b,p.other _ (h.1 i ie)]
    simp [f,b]
  have cross (i) (ib : i ∈ B) (j) (je : j ∈ E) (out : j ∉ B) (e : G.Adj i j) :
      f i ≠ f j := by
    have ie := free.1 ib
    simp only [f,ite_eq_left ib,ite_eq_right out]
    intro eq
    apply out
    apply free.2 i ib j je e
    rcases k _ ie with a|a <;> rcases k _ je with b|b <;> rw [a,b] at eq
    · exact eq
    · exact (pc.2 i ie j je e (by
        simpa [p.twice _ (pc.1 _ ie),p.twice _ (pc.1 _ je)] using congrArg p.flip eq)).elim
    · rw [p.twice _ (pc.1 _ ie)] at eq
      exact (pc.2 i ie j je e eq).elim
    rw [p.twice _ (pc.1 _ ie)] at eq
    rw [eq,p.twice _ (pc.1 _ je)]
  refine ⟨f,⟨?_,?_⟩,?_,diff⟩
  · intro i ie
    unfold f
    split
    · exact p.bound _ (h.1 _ ie)
    exact h.1 _ ie
  · intro i ie j je e
    by_cases ib : i ∈ B <;> by_cases jb : j ∈ B
    · simp only [f,ite_eq_left ib,ite_eq_left jb]
      intro eq
      exact h.2 i ie j je e (by
        simpa [p.twice _ (h.1 _ ie),p.twice _ (h.1 _ je)] using congrArg p.flip eq)
    · exact cross i ib j je jb e
    · exact (cross j jb i ie ib e.symm).symm
    simpa [f,ib,jb] using h.2 i ie j je e
  intro i ie
  by_cases ib : i ∈ B
  · simp only [allows,f,ite_eq_left ib]
    rcases k _ ie with a | a
    · exact .inr (congrArg _ a)
    exact .inl ((congrArg p.flip a).trans (p.twice _ (pc.1 _ ie)))
  simpa [f,ib] using k i ie

/-- Either there is a simultaneous repair using the paired colours,
or one nonempty union of components receives no single hit from
*any* switch on either pair. -/
theorem repair (pc : Paint G E 4 c) (dis : Disjoint E D)
    (cap : ∀ z ∈ D, degIn G (E ∪ D) z ≤ 4) :
    Extends G 4 E D (p.allows c) ∨
      ∃ A ⊆ D, A.Nonempty ∧ ¬ Extends G 4 E A (p.allows c) ∧
        (∀ z ∈ A, ∀ u ∈ D, G.Adj z u → u ∈ A) ∧
        ∀ B, p.Free G E c B → (cutEdges G A B).card ≠ 1 := by
  by_cases yes : Extends G 4 E D (p.allows c)
  · exact .inl yes
  have base : Extends G 4 E ∅ (p.allows c) := ⟨c,by simpa using pc,fun _ _ => .inl rfl⟩
  obtain ⟨A,s,pos,no,cl,k,_⟩ := stalled base yes dis cap
  exact .inr ⟨A,s,pos,no,cl,fun _ a => k _ (p.turn pc a)⟩

#print axioms repair
end Pairing
end ThreeEdges.Palette
