import PairClosure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PairCount
open Finset
open scoped Classical
variable {X : Type} [Fintype X]

theorem crosses (A B : X → Finset X)
    (uniq : ∀ i j x y, x ∈ A i → y ∈ B i → x ∈ A j → y ∈ B j → i = j) :
    (∑ i, #(A i) * #(B i)) ≤ Fintype.card X ^ 2 := by
  let S := fun i => A i ×ˢ B i
  have dis : (↑(univ : Finset X) : Set X).PairwiseDisjoint S := by
    intro i _ j _ d
    apply disjoint_left.mpr
    rintro ⟨x,y⟩ a b
    exact d (uniq i j x y (mem_product.mp a).1 (mem_product.mp a).2
      (mem_product.mp b).1 (mem_product.mp b).2)
  have h := card_le_univ (univ.biUnion S)
  simpa only [card_biUnion dis,S,card_product,Fintype.card_prod,sq] using h

private theorem cubes (a b c : ℕ) : 3 * (a*b*c) ≤ a^3+b^3+c^3 := by
  have m : 0 ≤ (a : ℤ)+b+c := by positivity
  have d := mul_nonneg m (add_nonneg (add_nonneg (sq_nonneg ((a:ℤ)-b))
    (sq_nonneg ((b:ℤ)-c))) (sq_nonneg ((c:ℤ)-a)))
  zify
  linarith

theorem mean (a b c : ℕ) : 27 * (a*b*c) ≤ (a+b+c)^3 := by
  have s (u v w : ℕ) : 2*(u*v*w) ≤ u*v^2 + u*w^2 := by
    zify
    have m : 0 ≤ (u : ℤ) := by positivity
    linarith [mul_nonneg m (sq_nonneg ((v:ℤ)-w))]
  linarith [s a b c,s b a c,s c a b,cubes a b c]

def Separate (A B : X → Finset X) :=
  ∀ i j x y, x ∈ A i → y ∈ B i → x ∈ A j → y ∈ B j → i = j

theorem three [Nonempty X] (A B C : X → Finset X) (ab : Separate A B)
    (bc : Separate B C) (ca : Separate C A)
    {D : ℕ} (lo : ∀ i, D ≤ (#(A i) * #(B i) * #(C i)) ^ 2) :
    D ≤ Fintype.card X ^ 3 := by
  let N := Fintype.card X
  let f := fun i => #(A i) * #(B i) + #(B i) * #(C i) + #(C i) * #(A i)
  have some : ∃ i, f i ≤ 3*N := by
    by_contra! h
    have t := sum_lt_sum_of_nonempty (univ_nonempty (α := X)) (fun i _ => h i)
    dsimp [f,N] at t
    rw [sum_const,card_univ,smul_eq_mul,sum_add_distrib,sum_add_distrib] at t
    linarith [crosses A B ab,crosses B C bc,crosses C A ca]
  obtain ⟨i,hi⟩ := some
  have u := Nat.pow_le_pow_left hi 3
  dsimp [f,N] at u
  linarith [mean (#(A i)*#(B i)) (#(B i)*#(C i)) (#(C i)*#(A i)),lo i]

theorem budget {D h a b c x y z : ℕ}
    (sum : 2*(a+b+c)+D ≤ 6*h)
    (l : 2^h ≤ x*2^a) (m : 2^h ≤ y*2^b) (r : 2^h ≤ z*2^c) :
    2^D ≤ (x*y*z)^2 := by
  have e : 2^(h+h+h) ≤ (x*y*z)*2^(a+b+c) := by
    rw [pow_add,pow_add,pow_add,pow_add]
    exact (Nat.mul_le_mul (Nat.mul_le_mul l m) r).trans_eq (by ring)
  have f := Nat.pow_le_pow_left e 2
  rw [mul_pow,← pow_mul,← pow_mul] at f
  have g : 2^(D+(a+b+c)*2) ≤ (2:ℕ)^((h+h+h)*2) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_add] at g
  exact Nat.le_of_mul_le_mul_right (g.trans f) (by positivity)

/-- Each required agreement costs at most one bit. Differences of two
switches with identical edge parities satisfy all the agreements. -/
theorem room {W E : Type} [Fintype W] [Fintype E] (a b : E → W)
    (S : Finset (W → Bool))
    (allow : ∀ s, (∀ e, s (a e) = s (b e)) → s ∈ S) :
    2^Fintype.card W ≤ S.card * 2^Fintype.card E := by
  let code := fun (s : W → Bool) e => xor (s (a e)) (s (b e))
  let F := fun c => univ.filter (fun s => code s = c)
  have h (c) : (F c).card ≤ S.card := by
    by_cases n : (F c).Nonempty
    · obtain ⟨s,m⟩ := n
      apply card_le_card_of_injOn (fun t w => xor (s w) (t w))
      · intro t l
        apply allow
        intro e
        have d := congrFun ((mem_filter.mp m).2.trans (mem_filter.mp l).2.symm) e
        change xor (s (a e)) (s (b e)) = xor (t (a e)) (t (b e)) at d
        exact (show ∀ u v w x : Bool, xor u v = xor w x → xor u w = xor v x by decide)
          _ _ _ _ d
      intro t _ u _ e
      funext w
      have d := congrFun e w
      cases h : s w <;> simpa [h] using d
    simp [not_nonempty_iff_eq_empty.mp n]
  have d := sum_le_sum (s := univ) (fun c _ => h c)
  unfold F at d
  rw [sum_card_fiberwise_eq_card_filter,sum_const,smul_eq_mul] at d
  simpa [Fintype.card_fun,mul_comm] using d

/-- Three transverse partitions, with a total budget for the three systems
of simultaneous switches at every extendable trace. -/
theorem traceBound [Nonempty X] {h D : ℕ}
    (A B C : X → Finset X) (ab : Separate A B) (bc : Separate B C) (ca : Separate C A)
    (bill : ∀ i, ∃ a b c : ℕ, 2*(a+b+c)+D ≤ 6*h ∧
      2^h ≤ #(A i)*2^a ∧ 2^h ≤ #(B i)*2^b ∧ 2^h ≤ #(C i)*2^c) :
    2^D ≤ Fintype.card X ^ 3 := by
  apply three A B C ab bc ca
  intro i
  obtain ⟨_,_,_,h,l,m,r⟩ := bill i
  exact budget h l m r

end PairCount

#print axioms PairCount.traceBound
#print axioms PairCount.room
