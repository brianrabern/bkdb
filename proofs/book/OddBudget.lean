import FourForbids

/-! # The cost of a minimal obstruction

Count the odd intersections of a part with a minimal family. At
least half are singletons. Unless the part has at least four points,
at least three fifths are singletons.
-/
namespace ThreeEdges.Rotate
open Finset
open scoped Classical
variable {V I T J : Type} [DecidableEq I] [DecidableEq V]
    {H : Finset V} {b : V → I} {U : T → Finset V} {R : J → Finset V}
    [Fintype T] [Fintype J] {A : Finset J} {i : I} {c : V → Ink}

noncomputable def singles (b : V → I) (R : J → Finset V) (A : Finset J) (i : I) :=
  (hits b R A i).filter fun j => (slice b (R j) i).card = 1

omit [DecidableEq I] [DecidableEq V] [Fintype J] in
theorem odd_cost {B : Finset J} {w : J → ℕ} (h : ∀ j ∈ B, Odd (w j)) :
    3 * B.card ≤ (∑ j ∈ B, w j) + 2 * (B.filter fun j => w j = 1).card := by
  rw [card_filter,mul_sum,← sum_add_distrib]
  have le (j) (m : j ∈ B) : 3 ≤ w j + 2 * (if w j = 1 then 1 else 0) := by
    obtain ⟨a,e⟩ := h j m
    split <;> omega
  simpa [mul_comm] using sum_le_sum le

theorem local_bound
    (sub : ∀ t, U t ⊆ H)
    (pairs : ∀ t i, touches b U i t → (slice b (U t) i).card = 2)
    (inc : ∀ j, R j ⊆ H) (bad : Blocked H b U R A) (ok : GoodOff H b U R A i c)
    (cost : 2 * loadAt b U i + ∑ j, (slice b (R j) i).card ≤ 9) :
    let n := (hits b R A i).card
    let s := (singles b R A i).card
    2 ≤ s ∧ n ≤ 2 * s ∧ (n < 4 → n = s) ∧
      (3 * n ≤ 5 * s ∨
        (n = 4 ∧ s = 2 ∧ (slice b H i).card ≥ 4 ∧
          ∃ j ∈ A, 3 ≤ (slice b (R j) i).card)) := by
  classical
  let B := hits b R A i
  let E := singles b R A i
  let w (j) := (slice b (R j) i).card
  have odd (j) (m : j ∈ B) : Odd (w j) := (mem_filter.mp m).2
  have small : E ⊆ B := filter_subset ..
  have le := card_le_card small
  have low : 3 * B.card ≤ (∑ j ∈ B, w j) + 2 * E.card := odd_cost odd
  have upper : ∑ j ∈ B, w j ≤ ∑ j, w j := sum_le_sum_of_subset (subset_univ _)
  change 2 * loadAt b U i + ∑ j, w j ≤ 9 at cost
  obtain ⟨two,four,_⟩ := pressure sub pairs bad ok (by omega)
  change 2 ≤ B.card at two
  change loadAt b U i ≤ 2 → 4 ≤ B.card at four
  change 2 ≤ E.card ∧ B.card ≤ 2 * E.card ∧ _ ∧ (3 * B.card ≤ 5 * E.card ∨ _)
  refine ⟨by omega,by omega,by change B.card < 4 → B.card = E.card; omega,?_⟩
  by_cases cheap : 3 * B.card ≤ 5 * E.card
  · exact Or.inl cheap
  have free : loadAt b U i = 0 := by omega
  have nb : B.card = 4 := by omega
  have ne : E.card = 2 := by omega
  have only (j) (m : j ∈ A) (n : j ∉ B) : w j = 0 := by
    have k : w j + ∑ l ∈ B, w l ≤ ∑ l, w l := by
      rw [← sum_insert n]
      exact sum_le_sum_of_subset (subset_univ _)
    by_contra h
    have even := Nat.not_odd_iff_even.mp (show ¬Odd (w j) from
      fun a => n (mem_filter.mpr ⟨m,a⟩))
    obtain ⟨a,e⟩ := even
    omega
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < E.card by omega)
  have one : w a = 1 := (mem_filter.mp ha).2
  obtain ⟨d,e,neq,eq⟩ := card_eq_two.mp (show (B \ E).card = 2 by
    rw [card_sdiff_of_subset small,nb,ne])
  have md : d ∈ B \ E := by rw [eq]; simp
  have me : e ∈ B \ E := by rw [eq]; simp
  have big (j) (m : j ∈ B \ E) : 3 ≤ w j := by
    obtain ⟨l,h⟩ := mem_sdiff.mp m
    have n : w j ≠ 1 := fun u => h (mem_filter.mpr ⟨l,u⟩)
    obtain ⟨k,p⟩ := odd j l
    omega
  have subset (j) : slice b (R j) i ⊆ slice b H i := filter_subset_filter _ (inc j)
  refine Or.inr ⟨nb,ne,?_,d,(mem_filter.mp (mem_sdiff.mp md).1).1,big d md⟩
  by_contra! h
  have whole (j) (m : j ∈ B \ E) : slice b (R j) i = slice b H i :=
    eq_of_subset_of_card_le (subset _) (le_trans (by omega : (slice b H i).card ≤ 3) (big j m))
  have three : (slice b H i).card = 3 :=
    le_antisymm (by omega) ((big d md).trans (card_le_card (subset _)))
  have force := rigid sub pairs bad ok free nb only a d e (small ha)
    (mem_sdiff.mp md).1 (mem_sdiff.mp me).1 neq (by rw [whole d md,whole e me])
  rw [whole d md] at force
  exact one_three ok.1.1 (subset a) one three force


/-- `Hard` records the necessary local conditions on the *same*
nonempty family, after all paired requests have been discharged. -/
def Hard (b : V → I) (R : J → Finset V) (A : Finset J) (sparse : Prop) :=
  A.Nonempty ∧ ∀ i, (hits b R A i).Nonempty →
    let n := (hits b R A i).card
    let s := (singles b R A i).card
    2 ≤ s ∧ n ≤ 2 * s ∧ (sparse → 3 * n ≤ 5 * s) ∧
    (n < 4 → n = s)

omit [DecidableEq I] [DecidableEq V] [Fintype J] in
theorem sum_hits [Fintype I] (A : Finset J) (w : J → I → Prop)
    [∀ j i, Decidable (w j i)] :
    (∑ i, (A.filter fun j => w j i).card) =
    ∑ j ∈ A, (univ.filter (w j)).card := by
  simp only [card_filter]
  rw [sum_comm]

noncomputable def oddCount [Fintype I] (b : V → I) (B : Finset V) :=
  (univ.filter fun i => Odd (slice b B i).card).card
noncomputable def singleCount [Fintype I] (b : V → I) (B : Finset V) :=
  (univ.filter fun i => (slice b B i).card = 1).card

omit [DecidableEq V] [Fintype J] in
theorem Hard.witness [Fintype I] {sparse : Prop} (h : Hard b R A sparse)
    {l r : ℕ} (rates : l = 1 ∧ r = 2 ∨ sparse ∧ l = 3 ∧ r = 5) :
    ∃ j ∈ A, l * oddCount b (R j) ≤ r * singleCount b (R j) := by
  have le (i) : l * (hits b R A i).card ≤ r * (singles b R A i).card := by
    rcases (hits b R A i).eq_empty_or_nonempty with e|m
    · simp [e]
    obtain ⟨_,n,k,_⟩ := h.2 i m
    rcases rates with ⟨rfl,rfl⟩|⟨s,rfl,rfl⟩
    · simpa using n
    exact k s
  have eq (i) : singles b R A i = A.filter fun j => (slice b (R j) i).card = 1 := by
    ext j
    simp only [singles,hits,mem_filter]
    exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,by rw [a.2]; decide⟩,a.2⟩⟩
  have k := sum_le_sum (s := univ) (fun i _ => le i)
  simp only [← mul_sum,eq,hits] at k
  rw [sum_hits A (fun j i => Odd (slice b (R j) i).card),
    sum_hits A (fun j i => (slice b (R j) i).card = 1),mul_sum,mul_sum] at k
  by_contra! no
  exact (sum_lt_sum_of_nonempty h.1 no).not_ge k

end ThreeEdges.Rotate
