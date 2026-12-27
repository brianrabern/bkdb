import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! A cover exchange at an originally fixed clique.
See docs/TRIANGLE_REOPEN.md, sections 3 and 4. -/
namespace TripleFixed
open Finset
variable {V I S : Type*} [DecidableEq V] [DecidableEq I]
  {C : Finset I} {W E P : Finset V} {N : I → Finset V}

omit [DecidableEq I] in
/-- At a single old end, at least one of two allowed ports avoids
it, since these ports have disjoint pairs of ends. -/
theorem avoid {B : Finset I} {v : V} (free : 2 ≤ B.card)
    (one : (B.filter fun i => v ∈ N i).card ≤ 1) :
    ∃ i ∈ B, Disjoint (N i) {v} := by
  by_contra! bad
  have eq : (B.filter fun i => v ∈ N i) = B := by
    apply filter_true_of_mem
    intro i h
    simpa using bad i h
  rw [eq] at one
  omega

/-- If every other clique can avoid the old ends using allowed
ports, the swapped set is a feasible cover. -/
theorem feasible {Picks : I → Finset (Finset V)} {a : I}
    (alt : P ∈ Picks a)
    (avoid : ∀ i ∈ C, i ≠ a → ∃ Q ∈ Picks i, Q ⊆ W ∧ Disjoint Q E) :
    ∀ i ∈ C, ∃ Q ∈ Picks i, Q ⊆ (W \ E) ∪ P := by
  intro i hi
  by_cases h : i = a
  · subst i
    exact ⟨P,alt,subset_union_right⟩
  obtain ⟨Q,m,q,d⟩ := avoid i hi h
  exact ⟨Q,m,fun v hv => mem_union_left _ (mem_sdiff.mpr
    ⟨q hv,fun ve => disjoint_left.mp d hv ve⟩)⟩

def full (C : Finset I) (N : I → Finset V) (W : Finset V) :=
  C.filter fun i => N i ⊆ W

omit [DecidableEq I] in
/-- A cover minimizing the number of full cliques, then its own
size, admits no proper feasible subcover. -/
theorem minimal {U : Finset V} (sub : U ⊆ W)
    (opt : (full C N W).card ≤ (full C N U).card)
    (tie : (full C N W).card = (full C N U).card → W.card ≤ U.card) :
    U = W := by
  apply eq_of_subset_of_card_le sub
  apply tie
  apply le_antisymm opt
  apply card_le_card
  intro i m
  obtain ⟨a,b⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨a,Subset.trans b sub⟩

omit [DecidableEq I] in
/-- A fixed clique misses at least three distinct lows. Adding two
cannot make it full. -/
theorem gain_bound {i : I} (pair : P.card = 2)
    (gain : i ∈ full C N ((W \ E) ∪ P)) :
    (N i \ W).card ≤ 2 := by
  apply le_trans _ (le_of_eq pair)
  apply card_le_card
  intro x hx
  obtain ⟨m,n⟩ := mem_sdiff.mp hx
  exact (mem_union.mp ((mem_filter.mp gain).2 m)).resolve_left
    (fun h => n (mem_sdiff.mp h).1)

omit [DecidableEq I] in
/-- Every old full clique touching a removed end is lost. -/
theorem loss {i : I} (diff : Disjoint E P) (touch : ¬ Disjoint (N i) E) :
    i ∉ full C N ((W \ E) ∪ P) := by
  intro h
  apply touch
  apply disjoint_left.mpr
  intro v m ve
  rcases mem_union.mp ((mem_filter.mp h).2 m) with w|p
  · exact (mem_sdiff.mp w).2 ve
  · exact disjoint_left.mp diff ve p

/-- On switching, the full cliques lost have to be replaced. -/
theorem balance {A B L : Finset I} (opt : A.card ≤ B.card)
    (lost : L ⊆ A \ B) : L.card ≤ (B \ A).card := by
  have l := card_le_card lost
  have x := card_sdiff_add_card_inter A B
  have y := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at y
  omega

omit [DecidableEq I] in
/-- For any gained clique choose one originally missing low.
Every gaining move must use it. -/
theorem witness {i : I} (old : i ∉ full C N W) (m : i ∈ C) :
    ∃ v ∈ N i, v ∉ W ∧ ∀ E P : Finset V,
      i ∈ full C N ((W \ E) ∪ P) → v ∈ P := by
  have n : ¬ N i ⊆ W := fun h => old (mem_filter.mpr ⟨m,h⟩)
  obtain ⟨v,h,no⟩ := not_subset.mp n
  exact ⟨v,h,no,fun _ _ g =>
    (mem_union.mp ((mem_filter.mp g).2 h)).resolve_left
      (fun k => no (mem_sdiff.mp k).1)⟩

/-- In a cover with fewest full cliques, sum the losses
over any family of switches. T contains the partially free cliques.
At a low of i, at most three other cliques can offer a switch. -/
theorem total {M : Finset S} {T : Finset I}
    (drop add : S → Finset V) (lost : S → Finset I)
    (eligible : ∀ i ∈ C, i ∉ full C N W → (N i \ W).card ≤ 2 → i ∈ T)
    (small : ∀ j ∈ M, (add j).card = 2)
    (gone : ∀ j ∈ M, lost j ⊆ full C N W \ full C N ((W \ drop j) ∪ add j))
    (opt : ∀ j ∈ M, (full C N W).card ≤ (full C N ((W \ drop j) ∪ add j)).card)
    (cap : ∀ i ∈ T, ∀ v ∈ N i, v ∉ W → (M.filter fun j => v ∈ add j).card ≤ 3) :
    ∑ j ∈ M, (lost j).card ≤ 3*T.card := by
  let gain := fun j => full C N ((W \ drop j) ∪ add j) \ full C N W
  let R := fun j i => i ∈ gain j
  calc
    _ ≤ ∑ j ∈ M, (bipartiteAbove R T j).card := by
      apply sum_le_sum
      intro j hj
      apply le_trans (balance (opt j hj) (gone j hj))
      apply card_le_card
      intro i hi
      obtain ⟨g,n⟩ := mem_sdiff.mp hi
      exact mem_filter.mpr ⟨eligible i (mem_filter.mp g).1 n
        (gain_bound (small j hj) g),hi⟩
    _ = ∑ i ∈ T, (bipartiteBelow R M i).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
    _ ≤ ∑ _i ∈ T, (3:ℕ) := by
      apply sum_le_sum
      intro i hi
      by_cases h : (bipartiteBelow R M i).Nonempty
      · obtain ⟨j,hj⟩ := h
        obtain ⟨g,n⟩ := mem_sdiff.mp (show i ∈ gain j from (mem_filter.mp hj).2)
        obtain ⟨v,m,no,f⟩ := witness n (mem_filter.mp g).1
        apply le_trans _ (cap i hi v m no)
        apply card_le_card
        intro k hk
        obtain ⟨hm,hg⟩ := mem_filter.mp hk
        exact mem_filter.mpr ⟨hm,f _ _ (mem_sdiff.mp (show i ∈ gain k from hg)).1⟩
      · simp [not_nonempty_iff_eq_empty.mp h]
    _ = _ := by simp [Nat.mul_comm]

/-- Each fixed mark has three alternatives. We drop the end
with more full contacts, which pays for at least half of them. -/
theorem contacts {t l p F : ℕ} (inc : t ≤ 2*l) (cost : 3*l+3*p ≤ 3*F) :
    t+2*p ≤ 2*F := by omega

/-- p,q,z are the double cliques with four, three, two allowed
ports. e counts missing contacts below the resulting 8,7,6 caps. -/
theorem initial {D m F p q z r e n t : ℕ}
    (rows : n = 2*(p+q+z)+r+D) (free : p+q+z ≤ F)
    (capacity : 3*n+e = 8*p+7*q+6*z+3*r)
    (fixed : n+2*F ≤ 2*m)
    (touch : 8*p ≤ e+t) (credit : t+2*p ≤ 2*F) :
    33*D+10*z+3*r+4*(F-(p+q+z))+9*e ≤ 6*m := by omega

theorem order {D m z r f e : ℕ} (floor : 10 ≤ D)
    (bound : 33*D+10*z+3*r+4*f+9*e ≤ 6*m) :
    55 ≤ m ∧ 330 ≤ 6*m := by omega

/-- Shape of a possible obstruction at equality. -/
theorem equality {D F p q z r e n t : ℕ}
    (floor : 10 ≤ D)
    (rows : n = 2*(p+q+z)+r+D) (free : p+q+z ≤ F)
    (capacity : 3*n+e = 8*p+7*q+6*z+3*r)
    (fixed : n+2*F ≤ 2*55)
    (touch : 8*p ≤ e+t) (credit : t+2*p ≤ 2*F) :
    D = 10 ∧ F = 25 ∧ p = 5 ∧ q = 20 ∧ z = 0 ∧ r = 0 ∧ e = 0 ∧ n = 60 := by
  have := initial rows free capacity fixed touch credit
  omega

omit [DecidableEq I] in
/-- At equality all free cliques have at least three allowed ports,
so avoiding both ends is possible. -/
theorem avoidBoth {B : Finset I} (two : E.card = 2) (free : 3 ≤ B.card)
    (single : ∀ v ∈ E, (B.filter fun i => v ∈ N i).card ≤ 1) :
    ∃ i ∈ B, Disjoint (N i) E := by
  by_contra! bad
  have a : B.card * 1 ≤ E.card * 1 := by
    apply card_mul_le_card_mul (fun i v => v ∈ N i) _ single
    intro i hi
    obtain ⟨v,h,m⟩ := not_disjoint_iff.mp (bad i hi)
    exact card_pos.mpr ⟨v,mem_filter.mpr ⟨m,h⟩⟩
  omega

omit [DecidableEq I] in
/-- Dropping both ends instead of one retains optimality in
the first objective if the one-end switch broke even. -/
theorem both {v : V} (m : v ∈ E)
    (opt : (full C N W).card ≤ (full C N ((W \ E) ∪ P)).card)
    (tie : (full C N ((W \ {v}) ∪ P)).card ≤ (full C N W).card) :
    (full C N ((W \ E) ∪ P)).card = (full C N W).card := by
  apply le_antisymm _ opt
  apply le_trans _ tie
  apply card_le_card
  intro i h
  obtain ⟨mi,n⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨mi,fun x hx => ?_⟩
  rcases mem_union.mp (n hx) with a|b
  · obtain ⟨w,o⟩ := mem_sdiff.mp a
    exact mem_union_left _ (mem_sdiff.mpr ⟨w,fun r => o (singleton_subset_iff.mpr m r)⟩)
  · exact mem_union_right _ b

/-- At a second, equally optimal cover, an old fixed clique that
retains its original mark would have two, seven or eight covered
neighbors. Meeting one of the new ends leaves it strictly between. -/
theorem isolated {B : Finset V}
    (old : (B ∩ W).card = 2) (keep : Disjoint B E)
    (size : P.card = 2) (out : Disjoint W P)
    (shape : (B ∩ ((W \ E) ∪ P)).card = 2 ∨ 7 ≤ (B ∩ ((W \ E) ∪ P)).card) :
    Disjoint B P := by
  have eq : B ∩ (W \ E) = B ∩ W := by
    ext x
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,fun m => disjoint_left.mp keep h.1 m⟩⟩
  rw [inter_union_distrib_left,eq,card_union_of_disjoint
    (Disjoint.mono inter_subset_right inter_subset_right out)] at shape
  have cap := card_le_card (show B ∩ P ⊆ P from inter_subset_right)
  exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))

omit [DecidableEq I] in
/-- Six different external neighbors per fixed clique cannot be
private when the equality counts hold. -/
theorem overlap {K : Finset I} {U : Finset V}
    (fixed : K.card = 30) (outside : U.card = 50)
    (many : ∀ i ∈ K, (U.filter fun x => x ∈ N i).card = 6) :
    ∃ x ∈ U, 2 ≤ (K.filter fun i => x ∈ N i).card := by
  by_contra! h
  have a : K.card * 6 ≤ U.card * 1 := by
    apply card_mul_le_card_mul (fun i x => x ∈ N i)
    · exact fun i mi => le_of_eq (many i mi).symm
    · intro x hx
      exact Nat.le_of_lt_succ (h x hx)
  omega

#print axioms avoidBoth
#print axioms both
#print axioms isolated
#print axioms overlap
#print axioms avoid
#print axioms feasible
#print axioms minimal
#print axioms equality
#print axioms gain_bound
#print axioms loss
#print axioms total
#print axioms contacts
#print axioms initial
#print axioms order
end TripleFixed
