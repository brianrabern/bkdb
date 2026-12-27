import TwoBit
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! Local counts and the pivot argument for docs/PAIR_RANK.md.
The input to the pivot argument is a systematic basis of row dependencies. -/
namespace PairRank
open Finset

/-- Local rank on two cliques with the same incident rows. With
both retained, the aligned six-row configuration has been removed. -/
theorem local_bound {d k s : ℕ} (used : 0 < d) (cap : d ≤ 6)
    (inc : 1 ≤ k) (omitted : s ≤ 2)
    (one : s < 2 → d ≤ 2*k)
    (six : d = 6 → s = 0 → 4 ≤ k) :
    d ≤ k + 2 + 2*s ∧ (d = k + 2 + 2*s → s = 0) := by omega

variable {I L : Type*} [DecidableEq I] [DecidableEq L]

def star (E : L → Finset I) (X : Finset L) (i : I) :=
  X.filter fun x => i ∈ E x

/-- No two different binary dependencies of weight at least four,
whose sum also has weight at least four, fit on the same five rows. -/
theorem incompatible {A B : Finset L} (a : 4 ≤ A.card) (b : 4 ≤ B.card)
    (sum : 4 ≤ (A \ B).card + (B \ A).card) (small : (A ∪ B).card ≤ 5) : False := by
  have h := card_union_add_card_inter A B
  have l := card_sdiff_add_card_inter A B
  have r := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at r
  omega

/-- One component of the paired support graph. P indexes the pivots,
D their fundamental dependencies. A tight star is spanned on restriction
by just its own pivots. The hypothesis lock records the consequence
that all other pivot dependencies vanish at this star. -/
theorem paired {V : Finset I} {P : Finset L} {s : I → ℕ}
    (E : L → Finset I) (D : L → Finset L)
    (nonempty : V.Nonempty)
    (two : ∀ x ∈ P, (E x).card = 2)
    (inside : ∀ x ∈ P, ∀ y ∈ D x, E y ⊆ V ∧ (E y).card = 2)
    (cap : ∀ i ∈ V, (star E P i).card ≤ 2 + 2*s i)
    (tight : ∀ i ∈ V, (star E P i).card = 2 + 2*s i → s i = 0)
    (lock : ∀ i ∈ V, (star E P i).card = 2 + 2*s i →
      ∀ x ∈ P, ∀ y ∈ D x, i ∈ E y → i ∈ E x)
    (weight : (∀ i ∈ V, s i = 0) → ∀ x ∈ P, 4 ≤ (D x).card)
    (distance : (∀ i ∈ V, s i = 0) → ∀ x ∈ P, ∀ y ∈ P, x ≠ y →
      4 ≤ (D x \ D y).card + (D y \ D x).card)
    (degree : ∀ i ∈ V, ∀ x ∈ star E P i, ∀ y ∈ star E P i, (D x ∪ D y).card ≤ 6)
    (bundle : ∀ x ∈ P, ∀ y ∈ P, (∀ z ∈ D x ∪ D y, E z = E x) →
      (D x ∪ D y).card ≤ 5)
    (vertices : ∀ x ∈ P, E x ⊆ V) :
    P.card < V.card + ∑ i ∈ V, s i := by
  have count : ∑ i ∈ V, (star E P i).card = P.card * 2 := by
    let R := fun (x : L) (i : I) => i ∈ E x
    change ∑ i ∈ V, (bipartiteBelow R P i).card = _
    rw [← sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    calc
      _ = ∑ _x ∈ P, 2 := by
        apply sum_congr rfl
        intro x h
        have eq : bipartiteAbove R V x = E x := by
          ext i
          exact (mem_filter.trans (and_iff_right_of_imp (fun k => vertices x h k)))
        rw [eq,two x h]
      _ = _ := by simp
  have total : ∑ i ∈ V, (2+2*s i) = V.card * 2 + 2 * ∑ i ∈ V, s i := by
    simp [sum_add_distrib,mul_sum]
  by_contra! bad
  have full (i) (hi : i ∈ V) : (star E P i).card = 2+2*s i := by
    by_contra n
    have lt := sum_lt_sum cap ⟨i,hi,lt_of_le_of_ne (cap _ hi) n⟩
    omega
  have free : ∀ i ∈ V, s i = 0 := fun i hi => tight i hi (full i hi)
  have weight := weight free
  have distance := distance free
  have supported (x) (px : x ∈ P) (y) (dy : y ∈ D x) : E y = E x := by
    obtain ⟨yv,cy⟩ := inside x px y dy
    exact eq_of_subset_of_card_le
      (fun i m => lock i (yv m) (full i (yv m)) x px y dy m)
      (by rw [two x px,cy])
  obtain ⟨i,hi⟩ := nonempty
  have c := full i hi
  rw [tight i hi c] at c
  obtain ⟨x,mx,y,my,ne⟩ := one_lt_card.mp (show 1 < (star E P i).card by omega)
  have px := (mem_filter.mp mx).1
  have py := (mem_filter.mp my).1
  have eq : E x = E y := by
    by_contra neq
    have ds : Disjoint (D x) (D y) := disjoint_left.mpr fun z m n =>
      neq ((supported x px z m).symm.trans (supported y py z n))
    have big := degree i hi x mx y my
    rw [card_union_of_disjoint ds] at big
    have sz := weight x px
    have hz := weight y py
    omega
  apply incompatible (weight x px) (weight y py) (distance x px y py ne)
  refine bundle x px y py ?_
  intro z hz
  rcases mem_union.mp hz with m|m
  · exact supported x px z m
  · exact (supported y py z m).trans eq.symm

/-- Cost of projecting onto one support with t distinct rows. -/
def price (t : ℕ) : ℕ := if t < 4 then t else t-1

theorem projected {t q s : ℕ} (sizes : 1 ≤ t ∧ t ≤ 5)
    (base : 1 ≤ q)
    (distinct : s = 0 → (2 ≤ t → 2 ≤ q) ∧ (3 ≤ t → 3 ≤ q) ∧ (5 ≤ t → 4 ≤ q))
    (port : s < 4 → t ≤ 2*q) : price t ≤ q+s := by
  unfold price
  split <;> omega

/-- Two distinct supports. If there is a shortfall then their two
groups both have size four and the exclusive columns cost two each. -/
theorem two_groups {x y k u v : ℕ}
    (sizes : 1 ≤ y ∧ y ≤ x ∧ x ≤ 5)
    (shared : x+y ≤ 8) (left : x ≤ 2*u) (right : y ≤ 2*v)
    (a : price x + v ≤ k) (b : price y + u ≤ k)
    (short : k+2 < x+y) :
    x = 4 ∧ y = 4 ∧ k = 5 ∧ u = 2 ∧ v = 2 := by
  unfold price at *
  split at a <;> split at b <;> omega

/-- At equality only one clique can be shared. -/
theorem only_one {x common : ℕ} (overlap : 1 ≤ common)
    (size : x = 4) (cap : 2 ≤ common → 2*x ≤ 6) : common = 1 := by omega

/-- Any maximum packing uses all exterior rows and two complete
inside bases. Thus the exterior rows in each part are independent
modulo that whole inside row space. -/
theorem outside {n r w a b i j : ℕ}
    (ext : a+b ≤ n) (narrow : i ≤ r) (wide : j ≤ w)
    (taken : n+r+w ≤ a+b+i+j) :
    a+b = n ∧ i = r ∧ j = w := by omega

#print axioms paired
#print axioms two_groups
#print axioms projected

open TwoBit

variable {K : Type*} (cl : L → Fin 4 → I) (port : L → Fin 4 → Color)

def bottom (t : I → Bool) (x : L) :=
  parity fun j => (port x j).2 ^^ t (cl x j)

omit [DecidableEq I] [DecidableEq L] in
/-- Changing the second bit at just one entry reverses parity even
after arbitrary clique translations. -/
theorem split_pair (t : I → Bool) (x y : L) (same : cl x = cl y)
    (other : ∀ j : Fin 4, j ≠ 0 → (port x j).2 = (port y j).2)
    (diff : (port x 0).2 ≠ (port y 0).2) :
    bottom cl port t x ≠ bottom cl port t y := by
  simp only [bottom,parity,same,other 1 (by decide),other 2 (by decide),other 3 (by decide)]
  generalize (port x 0).2 = a, (port y 0).2 = b at *
  generalize t (cl y 0) = u, (port y 1).2 = c, t (cl y 1) = v,
    (port y 2).2 = d, t (cl y 2) = w, (port y 3).2 = e, t (cl y 3) = z
  revert u c v d w e z
  cases a <;> cases b <;> first | contradiction | decide

omit [DecidableEq I] [DecidableEq L] in
/-- The exterior is split in advance. For the twin rows the choice
of which one needs a first-bit equation can wait until after the
second-bit equations have been solved. -/
theorem repair (A B : L → Prop) (tw : K → Bool → L)
    (cover : ∀ x, A x ∨ B x ∨ ∃ k i, x = tw k i)
    (narrow : Narrow cl B)
    (opposite : ∀ t k, bottom cl port t (tw k false) ≠ bottom cl port t (tw k true))
    (wide : ∀ pick : K → Bool, Wide cl port (fun x => A x ∨ ∃ k, x = tw k (pick k))) :
    Colorable cl port := by
  classical
  obtain ⟨t,ht⟩ := narrow (fun x => !(parity (fun j => (port x j).2)))
  let pick := fun k => bottom cl port t (tw k false)
  obtain ⟨u,v,h⟩ := wide pick (fun x => !(parity (fun j => (port x j).1)))
  have ok (x : L) : ∃ c, ∀ j, c ≠ paint u v t (cl x j) (port x j) := by
    apply missing
    by_cases m : A x ∨ ∃ k, x = tw k (pick k)
    · left
      simp only [paint]
      rw [add,h x m]
      cases parity (fun j => (port x j).1) <;> rfl
    right
    rcases cover x with ax|bx|⟨k,i,rfl⟩
    · exact (m (.inl ax)).elim
    · simp only [paint]
      rw [add,ht x bx]
      cases parity (fun j => (port x j).2) <;> rfl
    · have bad : i ≠ pick k := fun eq => m (.inr ⟨k,by rw [eq]⟩)
      have ne := opposite t k
      change bottom cl port t (tw k i) = true
      unfold pick at bad
      cases i <;> cases a : bottom cl port t (tw k false) <;>
        cases b : bottom cl port t (tw k true) <;> simp_all
  exact ⟨paint u v t,fun x => (ok x).choose,proper u v t,fun x => (ok x).choose_spec⟩

#print axioms split_pair
#print axioms repair

def balanced (g : Fin 4 → Color) :=
  [g 0,g 1,g 2,g 3].countP (fun c => c.2) = 2

omit [DecidableEq I] [DecidableEq L] in
/-- Once the second coordinate is fixed only balanced rows need
attention. Any agreement on one of the two same-bit pairs suffices. -/
theorem repeated (high : I → Color → Color) (proper : ∀ i, Function.Injective (high i))
    (agree : ∀ x, balanced (fun j => high (cl x j) (port x j)) →
      ∃ i j, i ≠ j ∧ high (cl x i) (port x i) = high (cl x j) (port x j)) :
    Colorable cl port := by
  classical
  have ok (x : L) : ∃ c, ∀ j, c ≠ high (cl x j) (port x j) := by
    let g := fun j => high (cl x j) (port x j)
    by_contra! h
    have onto : Function.Surjective g := fun c => by
      obtain ⟨j,m⟩ := h c
      exact ⟨j,m.symm⟩
    have inj := ((Fintype.bijective_iff_surjective_and_card g).2 ⟨onto,by decide⟩).1
    have d (i j : Fin 4) (n : i ≠ j) : g i ≠ g j := fun eq => n (inj eq)
    have test : ∀ a b c e : Color,
        (a ≠ b ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧ c ≠ e) →
        [a,b,c,e].countP (fun v => v.2) = 2 := by decide
    have b : balanced g := test _ _ _ _
      ⟨d 0 1 (by decide),d 0 2 (by decide),d 0 3 (by decide),
       d 1 2 (by decide),d 1 3 (by decide),d 2 3 (by decide)⟩
    obtain ⟨i,j,n,m⟩ := agree x b
    exact n (inj m)
  exact ⟨high,fun x => (ok x).choose,proper,fun x => (ok x).choose_spec⟩

#print axioms repeated
#print axioms local_bound
#print axioms outside
end PairRank
