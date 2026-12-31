import BoundaryInherit

/-! # One colour certifies extension of a connected degree-list problem -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S L P Q R : Finset V} {x y z : V}
local notation "Hh" => hi G S
local notation "Ll" => lo G S

variable {A B U T H : Finset V} {v : V} {w : V → ℤ}
    {c d f : V → ℕ} {a b : ℕ}

namespace Score
variable {I : Type} {g : I → V → ℕ} {M : I → V → Finset ℕ} {F : V → Form V}

def initial (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : Form V :=
  (1,fun y => if G.Adj x y then -1 else 0)

omit [DecidableEq V] in
theorem initial_read (R : Finset V) (c : V → ℕ) (a : ℕ) (x : V) :
    read R (initial G x) c a =
      1 - ∑ y ∈ anchors G R x, if c y = a then (1 : ℤ) else 0 := by
  simp only [read,initial,anchors,sum_filter,sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro y _
  split_ifs <;> simp_all

omit [DecidableEq V] in
theorem trial_read (k : a < 4) (h : Set.InjOn c ↑(anchors G R x)) :
    read R (initial G x) c a = if a ∈ palette G R c x then 1 else 0 := by
  rw [initial_read,← sum_image h (f := fun b => if b = a then (1 : ℤ) else 0)]
  by_cases i : a ∈ (anchors G R x).image c <;> simp [palette,k,i]

theorem single_colour (p : Piece G R P) (hc : ∀ x ∈ R, c x < 4)
    (sol : ListCol G P (palette G R c)) :
    ∃ (F : Form V) (a : ℕ), a < 4 ∧ ¬ Bit (read R F c a) ∧
      ∀ d : V → ℕ, (∀ x ∈ R, d x < 4) → ¬ListCol G P (palette G R d) → Bit (read R F d a) := by
  let J := {d : V → ℕ // (∀ x ∈ R, d x < 4) ∧ ¬ListCol G P (palette G R d)}
  let g : J → V → ℕ := Subtype.val
  by_cases ne : Nonempty J
  · obtain ⟨i⟩ := ne
    have t : Chart G P R g (fun j => palette G R (g j)) (initial G) := by
      constructor
      · exact fun j => ⟨fun _ m => (tight_lists p j.property.2 m).1.ge,j.property.2⟩
      intro j v m a k
      exact trial_read k (tight_lists p j.property.2 m).2
    have no : ¬Inherits R g c := by
      intro inh
      obtain ⟨f,h,l⟩ := sol
      apply t.excludes (decompose p.conn p.ne) i hc i.property.1 inh l
      intro x m
      obtain ⟨u,o⟩ := mem_sdiff.mp (h x m)
      refine ⟨mem_range.mp u,?_⟩
      rw [initial_read,sum_eq_zero,sub_zero]
      exact fun y j => ite_eq_right fun e => o (mem_image.mpr ⟨_,j,e⟩)
    unfold Inherits at no
    push Not at no
    obtain ⟨W,b,l,h,k⟩ := no
    exact ⟨W,b,l,k,fun d m u => h ⟨d,m,u⟩⟩
  exact ⟨(2,fun _ => 0),0,by decide,by simp [read,Bit],fun d l m => (ne ⟨⟨d,l,m⟩⟩).elim⟩

/-- The chosen colour class alone suffices to preserve extendibility. -/
theorem preserve_class (p : Piece G R P) (hc : ∀ x ∈ R, c x < 4)
    (sol : ListCol G P (palette G R c)) :
    ∃ a < 4, ∀ d : V → ℕ, (∀ x ∈ R, d x < 4) →
      (∀ x ∈ R, c x = a ↔ d x = a) → ListCol G P (palette G R d) := by
  obtain ⟨F,a,k,n,h⟩ := single_colour p hc sol
  refine ⟨a,k,fun d l e => ?_⟩
  by_contra r
  apply n
  have eq : read R F c a = read R F d a := by
    unfold read
    exact congrArg _ (sum_congr rfl fun v j => by simp only [e v j])
  rw [eq]
  exact h d l r

#print axioms single_colour
end Score
end ThreeEdges.Boundary
