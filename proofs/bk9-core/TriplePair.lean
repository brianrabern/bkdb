import TripleJoin

/-! A spare pair can be separated forever in a system without a two-row cut.
The two spare ports A2 and B1 agree in one component but not in another. -/
namespace TripleCuts.PairExample
open Relation

abbrev T := C × C
def ok (a b c : C) := a = b ∨ a = c ∨ b = c
def proper (a b c : C) := a ≠ b ∧ a ≠ c ∧ b ≠ c

def good (f : Paint T) :=
  proper (f (0,0)) (f (0,1)) (f (0,2)) ∧
  proper (f (1,0)) (f (1,1)) (f (1,2)) ∧
  proper (f (2,0)) (f (2,1)) (f (2,2)) ∧
  ok (f (0,0)) (f (1,0)) (f (2,0)) ∧
  ok (f (0,0)) (f (1,0)) (f (2,1)) ∧
  ok (f (0,1)) (f (1,1)) (f (2,0)) ∧
  ok (f (0,1)) (f (1,2)) (f (2,2)) ∧
  ok (f (0,2)) (f (1,2)) (f (2,1))

def tied (f : Paint T) := f (0,2) = f (1,1)

set_option maxHeartbeats 1000000 in
theorem shape (f : Paint T) (h : good f) (e : tied f) :
    f (0,0) = f (1,0) ∧ f (0,1) = f (1,2) ∧ f (2,2) = f (0,0) := by
  unfold good ok proper at h
  unfold tied at e
  have three : ∀ a b c d : C, a ≠ b → a ≠ c → b ≠ c → d = a ∨ d = b ∨ d = c := by decide
  have all := three _ _ _ (f (1,0)) h.1.1 h.1.2.1 h.1.2.2
  have all' := three _ _ _ (f (1,2)) h.1.1 h.1.2.1 h.1.2.2
  have all'' := three _ _ _ (f (2,2)) h.1.1 h.1.2.1 h.1.2.2
  have c := three _ _ _ (f (0,0)) h.2.2.1.1 h.2.2.1.2.1 h.2.2.1.2.2
  have d := three _ _ _ (f (0,2)) h.2.2.1.1 h.2.2.1.2.1 h.2.2.1.2.2
  grind

/-- In a row with a fixed singleton, the agreeing pair has to stay together. -/
private theorem pair {a b c a' b' c' z : C} (same : a = b) (ne : a ≠ z) (one : c = z)
    (ha : a = z ↔ a' = z) (hb : b = z ↔ b' = z) (hc : c = z ↔ c' = z)
    (row : ok a' b' c') : a' = b' := by unfold ok at row; grind

theorem persist {f g : Paint T} (hf : good f) (hg : good g)
    (step : Near f g) (e : tied f) : tied g := by
  obtain ⟨a,b,c⟩ := shape f hf e
  obtain ⟨z,h⟩ := step
  have restore {x y : T} (ne : f x ≠ z) (u : f x = f y)
      (v : g x = g y) (ga : g x ≠ g (0,2)) (gb : g y ≠ g (1,1)) :
      tied g := by
    have hx := h x
    have hy := h y
    have ha := h (0,2)
    have hb := h (1,1)
    unfold tied at *
    have key : ∀ a b c w : C, a ≠ b → a ≠ c → b ≠ c → w = a ∨ w = b ∨ w = c := by decide
    by_cases az : g (0,2) = z
    · grind
    have := key _ _ _ (g (1,1)) ga (mt hx.mpr ne) az
    grind
  have all := (show ∀ a b c z : C, a ≠ b → a ≠ c → b ≠ c → z = a ∨ z = b ∨ z = c
    from by decide) _ _ _ z hf.2.2.1.1 hf.2.2.1.2.1 hf.2.2.1.2.2
  rcases all with rfl|rfl|rfl
  · have ne : f (0,0) ≠ f (2,0) := by rw [← c]; exact hf.2.2.1.2.1.symm
    exact restore ne a (pair a ne rfl (h _) (h _) (h _) hg.2.2.2.1) hg.1.2.1 hg.2.1.1
  · have ne : f (0,0) ≠ f (2,1) := by rw [← c]; exact hf.2.2.1.2.2.symm
    exact restore ne a (pair a ne rfl (h _) (h _) (h _) hg.2.2.2.2.1) hg.1.2.1 hg.2.1.1
  have ne : f (0,1) ≠ f (2,2) := by rw [c]; exact hf.1.1.symm
  exact restore ne b (pair b ne rfl (h _) (h _) (h _) hg.2.2.2.2.2.2.1) hg.1.2.2 hg.2.1.2.2.symm

def start : Paint T := fun x =>
  if x.1 = 0 then x.2 else if x.1 = 1 then (if x.2 = 0 then 2 else if x.2 = 1 then 0 else 1)
  else Equiv.swap 1 2 x.2

def solved : Paint T := fun x => if x.1 = 1 then Equiv.swap 0 1 x.2 else x.2

def other : Paint T := fun x =>
  if x.1 = 0 then x.2 else if x.1 = 1 then Equiv.swap 1 2 x.2
  else if x.2 = 0 then 1 else if x.2 = 1 then 2 else 0

theorem examples : good start ∧ ¬ tied start ∧ good other ∧ tied other := by
  unfold good ok proper start tied other
  decide

/-- Add the omitted row A2 B1 C2. From this defect a single batch solves
the system via A2 = C2, while A2 = B1 remains unreachable. -/
theorem defect :
    proper (start (0,2)) (start (1,1)) (start (2,2)) ∧
    good solved ∧ Near start solved ∧ solved (0,2) = solved (2,2) := by
  refine ⟨?_,?_,⟨0,?_⟩,?_⟩
  · unfold proper start
    decide
  · unfold good proper ok solved
    decide
  · rintro ⟨i,j⟩
    unfold start solved
    revert i j
    decide
  · rfl

theorem locked {g} (h : Path good start g) : ¬ tied g := by
  induction h with
  | refl => exact examples.2.1
  | tail _ s ih =>
    obtain ⟨a,b,z,k⟩ := s
    exact fun t => ih (persist b a ⟨z,fun x => (k x).symm⟩ t)

#print axioms examples
#print axioms defect
#print axioms locked
end TripleCuts.PairExample
