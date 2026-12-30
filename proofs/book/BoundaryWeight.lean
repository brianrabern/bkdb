import BoundaryCritical

/-! # What each colour contributes across a boundary -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V T : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D H S L : Finset V} {x y : V} {w : V → ℤ} {a : ℕ} {c : V → Colour}

def mark (w : V → ℤ) (M : V → Finset ℕ) (a : ℕ) (v : V) : ℤ :=
  if a ∈ M v then w v else 0

omit [DecidableRel G.Adj] in
theorem side_sum {M : V → Finset ℕ} {A B : Finset V} (v : V) (p : SplitAt G D A B v)
    (a : ℕ) (w : V → ℤ) :
    ∑ i ∈ A, mark w (restrictAt G A M v) a i =
      (∑ i ∈ A.erase v, mark w M a i) + mark w (restrictAt G A M v) a v := by
  rw [← sum_erase_add _ _ p.mem]
  congr 1
  apply sum_congr rfl
  intro i k
  simp only [mark,restrictAt,update_of_ne (mem_erase.mp k).1]

theorem cancel_list (b : Balanced G w D) {M : V → Finset ℕ} (m : Bad G D M) (a : ℕ) :
    ∑ i ∈ D, mark w M a i = 0 := by
  induction b generalizing M with
  | point x => simp [mark,m.empty]
  | @block U ne t k =>
    obtain ⟨A,h⟩ := lists_equal t ne m.1 m.2
    rw [sum_congr rfl (show ∀ i ∈ U, mark w M a i = if a ∈ A then w i else 0 from
      fun i u => by simp only [mark,(h i u).1])]
    by_cases r : a ∈ A <;> simp [r,k]
  | @cut U A B v p l r u z =>
    have cn := (Balanced.cut p l r).conn
    have h := u (m.side p cn)
    have k := z (m.side p.rev cn)
    rw [side_sum v p a w] at h
    rw [side_sum v p.rev a w] at k
    have d : (∑ i ∈ A ∪ B, mark w M a i) + (∑ i ∈ A ∩ B, mark w M a i) =
        (∑ i ∈ A, mark w M a i) + (∑ i ∈ B, mark w M a i) := sum_union_inter
    rw [p.join,p.meet,sum_singleton,← sum_erase_add A _ p.mem,
      ← sum_erase_add B _ p.rev.mem] at d
    have e : mark w M a v = mark w (restrictAt G A M v) a v +
        mark w (restrictAt G B M v) a v := by
      have dis : a ∈ blocked G A M v → a ∉ blocked G B M v :=
        fun h => Finset.disjoint_left.mp (exactSplit p cn m.1 m.2).1 h
      simp only [mark,restrictAt,update_self,← partition p m.2,mem_union]
      split_ifs <;> grind
    omega

def weight (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (w : V → ℤ) (x : V) :=
  ∑ i ∈ D, if G.Adj i x then w i else 0

/-- In every failure each colour class on the boundary has the same
weight. The weights can be chosen separately for each comparison. -/
theorem equation (p : Piece G H D) (b : Balanced G w D)
    (bad : ¬ListCol G D (traceList G H c)) (a : ℕ) (ha : a < 4) :
    (∑ x ∈ H, if number (c x) = a then weight G D w x else 0) = ∑ i ∈ D, w i := by
  classical
  let M := traceList G H c
  have h (i) (m : i ∈ D) :
      (∑ x ∈ H, if number (c x) = a then (if G.Adj i x then w i else 0) else 0) +
      mark w M a i = w i := by
    have l := count p bad i m a a
    simp only [pop,mem_singleton,mem_range,ha,ite_true,← mul_two,← sum_mul] at l
    have k : ((∑ x ∈ anchors G H i, if a = number (c x) then 1 else 0) : ℕ) +
        (if a ∈ M i then 1 else 0) = 1 := by unfold M; omega
    have g := congrArg (fun j : ℕ => (j : ℤ) * w i) k
    simp only [Nat.cast_add,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
      add_mul,sum_mul,ite_mul,one_mul,zero_mul,anchors,sum_filter] at g
    unfold mark
    convert g using 2
    apply sum_congr rfl
    intro x _
    split_ifs <;> grind
  have k := sum_congr rfl h
  rw [sum_add_distrib,cancel_list b (stuck p bad),add_zero,sum_comm] at k
  refine Eq.trans (sum_congr rfl ?_) k
  intro x _
  by_cases n : number (c x) = a <;> simp [n,weight]

end ThreeEdges.Boundary
