import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.Basic

/-! A two-bit coloring certificate for independent lows and high four-cliques.
The high vertices of clique i are indexed by the four ordered pairs of bits.
The labeling is chosen before testing the two systems. -/
namespace TwoBit
set_option maxHeartbeats 1200000

abbrev Color := Bool × Bool

def parity (f : Fin 4 → Bool) : Bool := f 0 ^^ f 1 ^^ f 2 ^^ f 3

theorem add (a b : Fin 4 → Bool) :
    parity (fun i => a i ^^ b i) = (parity a ^^ parity b) := by
  simp only [parity]
  generalize a 0 = x, a 1 = y, a 2 = z, a 3 = w
  generalize b 0 = u, b 1 = v, b 2 = r, b 3 = s
  revert x y z w u v r s
  decide

/-- Four distinct colors give even parity on each coordinate. -/
theorem missing (g : Fin 4 → Color)
    (h : parity (fun i => (g i).1) = true ∨ parity (fun i => (g i).2) = true) :
    ∃ c : Color, ∀ i, c ≠ g i := by
  by_contra! no
  have onto : Function.Surjective g := fun c => by
    obtain ⟨i,e⟩ := no c
    exact ⟨i,e.symm⟩
  have inj := (Fintype.bijective_iff_surjective_and_card g).2
    ⟨onto,by decide⟩
  have d (i j : Fin 4) (n : i ≠ j) : g i ≠ g j := fun eq => n (inj.1 eq)
  have neq := And.intro (d 0 1 (by decide)) (And.intro (d 0 2 (by decide))
    (And.intro (d 0 3 (by decide)) (And.intro (d 1 2 (by decide))
      (And.intro (d 1 3 (by decide)) (d 2 3 (by decide))))))
  simp only [parity] at h
  generalize g 0 = a, g 1 = b, g 2 = c, g 3 = e at h neq
  clear d inj onto no
  have test : ∀ a b c e : Color,
      ¬ (((a.1 ^^ b.1 ^^ c.1 ^^ e.1) = true ∨ (a.2 ^^ b.2 ^^ c.2 ^^ e.2) = true) ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧ c ≠ e) := by decide
  exact test a b c e ⟨h,neq⟩

variable {I L : Type*}

/-- One working bit per clique for the second coordinate, two for
the first. The second first-coordinate bit switches just the pair
of ports with second label true. -/
def paint (u v t : I → Bool) (i : I) (p : Color) : Color :=
  (p.1 ^^ (u i ^^ (v i && p.2)), p.2 ^^ t i)

theorem proper (u v t : I → Bool) (i : I) : Function.Injective (paint u v t i) := by
  intro p q
  unfold paint
  generalize u i = a, v i = b, t i = c
  exact (by decide : ∀ p q : Color, ∀ a b c : Bool,
    (p.1 ^^ (a ^^ (b && p.2)), p.2 ^^ c) = (q.1 ^^ (a ^^ (b && q.2)), q.2 ^^ c) → p = q) p q a b c

variable (cl : L → Fin 4 → I) (port : L → Fin 4 → Color)

def Wide (S : L → Prop) : Prop :=
  ∀ r : L → Bool, ∃ u v : I → Bool, ∀ x, S x →
    parity (fun j => u (cl x j) ^^ (v (cl x j) && (port x j).2)) = r x

def Narrow (cl : L → Fin 4 → I) (S : L → Prop) : Prop :=
  ∀ r : L → Bool, ∃ t : I → Bool, ∀ x, S x →
    parity (fun j => t (cl x j)) = r x

def Colorable : Prop :=
  ∃ (high : I → Color → Color) (low : L → Color),
    (∀ i, Function.Injective (high i)) ∧
    ∀ x j, low x ≠ high (cl x j) (port x j)

/-- Row independence of the two binary matrices suffices. There is
no order bound or condition on intersections between rows. -/
theorem color (S : L → Prop) (a : Wide cl port S)
    (b : Narrow cl (fun x => ¬ S x)) : Colorable cl port := by
  classical
  obtain ⟨u,v,h⟩ := a (fun x => !(parity (fun j => (port x j).1)))
  obtain ⟨t,k⟩ := b (fun x => !(parity (fun j => (port x j).2)))
  have ok (x : L) : ∃ c, ∀ j, c ≠ paint u v t (cl x j) (port x j) := by
    apply missing
    by_cases m : S x
    · left
      simp only [paint]
      rw [add,h x m]
      cases parity (fun j => (port x j).1) <;> rfl
    · right
      simp only [paint]
      rw [add,k x m]
      cases parity (fun j => (port x j).2) <;> rfl
  exact ⟨paint u v t,fun x => (ok x).choose,proper u v t,fun x => (ok x).choose_spec⟩

/-- In the rank obstruction, s cliques can each cost at most two
directions in the full matrix. -/
theorem obstruction {n r b q s : ℕ}
    (short : r+q+s < n) (base : r ≤ q) (extra : b ≤ q+2*s) :
    3*r+b+2 ≤ 2*n := by omega

/-- A minimal row witness of maximum shortfall loses no rank
in either matrix when one row is removed. -/
theorem no_coloop {n r q r' q' s : ℕ}
    (T : r' ≤ r) (B : q' ≤ q)
    (minimal : n - 1 + r + q + s < n + r' + q' + s) :
    r' = r ∧ q' = q := by omega

/-- An omitted clique must add both directions if ties favor
larger J. The final assumption bounds the gain by the number of
distinct present ports less one. -/
theorem omitted {s q q' ports : ℕ} (outside : 0 < s)
    (maximal : q+s < q'+(s-1)) (two : q' ≤ q+2)
    (dim : q'+1 ≤ q+ports) :
    q' = q+2 ∧ 3 ≤ ports := by omega

/-- On a row dependence, the four port parities within any
retained clique coincide. -/
theorem equal_bits (a b c d : Bool)
    (inc : (a ^^ b ^^ c ^^ d) = false)
    (hi : (c ^^ d) = false) (lo : (b ^^ d) = false) :
    a = b ∧ b = c ∧ c = d := by
  revert a b c d
  decide

#print axioms no_coloop
#print axioms omitted
#print axioms equal_bits

/-! Six lows on the same four cliques. A marginal has one special
color. Light means it is absent, heavy means it has probability 1/2.
Weights are in sixths. -/
namespace Bundle

def wt (t : Bool) (c j : Fin 4) : ℕ :=
  if t then (if j = c then 3 else 1) else (if j = c then 0 else 2)

abbrev Row := Fin 4 → ℕ

def pair (x y : Row) (i j : Fin 4) := x i * y j + x j * y i

def count (x y z w : Row) :=
  pair x y 0 1 * pair z w 2 3 + pair x y 0 2 * pair z w 1 3 +
  pair x y 0 3 * pair z w 1 2 + pair x y 1 2 * pair z w 0 3 +
  pair x y 1 3 * pair z w 0 2 + pair x y 2 3 * pair z w 0 1

set_option maxHeartbeats 6000000 in
/-- Name the first special color zero by color symmetry. -/
theorem rainbow : ∀ (a b c d : Bool) (j k l : Fin 4),
    count (wt a 0) (wt b j) (wt c k) (wt d l) ≤ 168 := by
  decide +kernel

theorem light : ∀ (j k l : Fin 4),
    count (wt false 0) (wt false j) (wt false k) (wt false l) ≤ 144 := by
  decide +kernel

theorem budget {n w : ℕ} (lo : 6 ≤ n) (hi : n ≤ 8)
    (six : w ≤ 168) (more : 7 ≤ n → w ≤ 144) : n*w < 6^4 := by
  have : n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases this with rfl|rfl|rfl <;> omega
end Bundle

#print axioms Bundle.rainbow
#print axioms Bundle.light
#print axioms Bundle.budget
#print axioms missing
#print axioms color
#print axioms obstruction
end TwoBit
