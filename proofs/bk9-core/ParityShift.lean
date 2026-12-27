import TwoBit

/-! A third option in the two-bit proof. Add a translation at each
clique. Each coordinate is in the kernel of the full incidence
matrix, so all previously enforced row parities survive. -/
namespace ParityShift
open TwoBit

variable {I L : Type*}
variable (cl : L → Fin 4 → I) (port : L → Fin 4 → Color)

def Preserves (z : I → Bool) : Prop :=
  ∀ x, parity (fun j => z (cl x j)) = false

def Flexible (C : L → Prop) (i j : L → Fin 4) : Prop :=
  ∀ d : L → Bool, ∃ z : I → Bool, Preserves cl z ∧
    ∀ x, C x → (z (cl x (i x)) ^^ z (cl x (j x))) = d x

def move (h : I → Color → Color) (s t : I → Bool) (v : I) (p : Color) : Color :=
  ((h v p).1 ^^ s v, (h v p).2 ^^ t v)

theorem translate (h : I → Color → Color) (s t : I → Bool)
    (proper : ∀ v, Function.Injective (h v)) :
    ∀ v, Function.Injective (move h s t v) := by
  intro v a b eq
  apply proper v
  have cancel : ∀ (a b : Color) (s t : Bool),
      (a.1 ^^ s, a.2 ^^ t) = (b.1 ^^ s, b.2 ^^ t) → a = b := by decide
  exact cancel _ _ (s v) (t v) eq

theorem repeat_missing (g : Fin 4 → Color) {a b : Fin 4}
    (ne : a ≠ b) (eq : g a = g b) : ∃ c, ∀ i, c ≠ g i := by
  by_contra! h
  have onto : Function.Surjective g := fun c => by
    obtain ⟨i,m⟩ := h c
    exact ⟨i,m.symm⟩
  exact ne (((Fintype.bijective_iff_surjective_and_card g).2 ⟨onto,by decide⟩).1 eq)

/-- Any partial parity solution can be completed by simultaneously
matching pairs with independent translation differences. -/
theorem finish (h : I → Color → Color) (proper : ∀ v, Function.Injective (h v))
    (C : L → Prop) (i j : L → Fin 4)
    (diff : ∀ x, C x → i x ≠ j x) (free : Flexible cl C i j)
    (odd : ∀ x, ¬ C x →
      parity (fun k => (h (cl x k) (port x k)).1) = true ∨
      parity (fun k => (h (cl x k) (port x k)).2) = true) :
    Colorable cl port := by
  classical
  let c := fun x k => h (cl x k) (port x k)
  obtain ⟨s,ps,hs⟩ := free (fun x => (c x (i x)).1 ^^ (c x (j x)).1)
  obtain ⟨t,pt,ht⟩ := free (fun x => (c x (i x)).2 ^^ (c x (j x)).2)
  have ok (x : L) : ∃ a, ∀ k, a ≠ move h s t (cl x k) (port x k) := by
    by_cases m : C x
    · have switch : ∀ a b u v : Bool, (u ^^ v) = (a ^^ b) → (a ^^ u) = (b ^^ v) := by
        decide
      apply repeat_missing _ (diff x m)
      exact Prod.ext (switch _ _ _ _ (hs x m)) (switch _ _ _ _ (ht x m))
    apply missing
    rcases odd x m with a|b
    · left
      simp only [move]
      rw [add,ps x,a]
      rfl
    · right
      simp only [move]
      rw [add,pt x,b]
      rfl
  exact ⟨move h s t,fun x => (ok x).choose,translate h s t proper,fun x => (ok x).choose_spec⟩

theorem color (A B C : L → Prop) (i j : L → Fin 4)
    (cover : ∀ x, A x ∨ B x ∨ C x)
    (wide : Wide cl port A) (narrow : Narrow cl B)
    (diff : ∀ x, C x → i x ≠ j x) (free : Flexible cl C i j) :
    Colorable cl port := by
  obtain ⟨u,v,h⟩ := wide (fun x => !(parity (fun k => (port x k).1)))
  obtain ⟨t,b⟩ := narrow (fun x => !(parity (fun k => (port x k).2)))
  apply finish cl port (paint u v t) (proper u v t) C i j diff free
  intro x nc
  rcases cover x with a|m|c
  · left
    simp only [paint]
    rw [add,h x a]
    cases parity (fun k => (port x k).1) <;> rfl
  · right
    simp only [paint]
    rw [add,b x m]
    cases parity (fun k => (port x k).2) <;> rfl
  · contradiction

/-- A single missed row needs just one separating translation. -/
theorem single (x : L) (i j : Fin 4) (z : I → Bool)
    (hz : Preserves cl z) (split : z (cl x i) ≠ z (cl x j)) :
    Flexible cl (fun y => y = x) (fun _ => i) (fun _ => j) := by
  intro d
  cases e : d x with
  | false =>
    refine ⟨fun _ => false, fun _ => rfl, ?_⟩
    intro y hy
    subst y
    exact e.symm
  | true =>
    refine ⟨z,hz,?_⟩
    intro y hy
    subst y
    rw [e]
    revert split
    cases z (cl x i) <;> cases z (cl x j) <;> decide

#print axioms finish
#print axioms color
#print axioms single
end ParityShift
