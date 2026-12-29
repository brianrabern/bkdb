import TwoDirections

/-! # The bit left over after the rotations

Each part may still swap the two colours of its unique active pair.
The allowed directions need not be the same in different parts.
-/
namespace ThreeEdges.Rotate
open Finset
open scoped Classical

variable {V I T J : Type} [DecidableEq I] [DecidableEq V]
    {H : Finset V} {b : V → I} {U : T → Finset V} {R : J → Finset V}

def Switch (d s : I → Ink) := ∀ i, s i = 0 ∨ s i = d i

/-- The parity incidence matrix has a binary right inverse. -/
def Isolate (b : V → I) (R : J → Finset V) :=
  ∀ j, ∃ take : I → Bool, ∀ k,
    Odd ((R k).filter fun x => take (b x) = true).card ↔ k = j

omit [DecidableEq V] [DecidableEq I] in
theorem onto [Fintype J] (isol : Isolate b R) (z : J → Ink) :
    ∃ s : I → Ink, ∀ j, (∑ x ∈ R j, s (b x)) = z j := by
  classical
  choose pick hits using isol
  refine ⟨fun i => ∑ j, if pick j i then z j else 0,fun k => ?_⟩
  rw [sum_comm]
  have eq (j) : (∑ x ∈ R k, if pick j (b x) then z j else 0) =
      if k = j then z j else 0 := by
    rw [← sum_filter,sum_const]
    split
    next e =>
      obtain ⟨m,h⟩ := (hits j k).mpr e
      rw [h,add_smul,mul_comm,mul_smul,two_smul,twice,smul_zero,one_smul,zero_add]
    next e =>
      obtain ⟨m,h⟩ := Nat.not_odd_iff_even.mp (fun t => e ((hits j k).mp t))
      rw [h,add_smul,← smul_add,twice,smul_zero]
  rw [sum_congr rfl (fun j _ => eq j)]
  simp

omit [DecidableEq I] in
theorem rot_sum (A : Finset V) (f : V → Ink) : rot (∑ x ∈ A, f x) = ∑ x ∈ A, rot (f x) := by
  induction A using Finset.induction_on with
  | empty => simp [rot_zero]
  | insert x A h ih => rw [sum_insert h,sum_insert h,rot_add,ih]

omit [DecidableEq I] in
theorem solve [Fintype J] (isol : Isolate b R)
    (d : I → Ink) (use : ∀ i, d i ≠ 0) (c : V → Ink) :
    ∃ s, Switch d s ∧ ∀ j, ∑ x ∈ R j, (c x + s (b x)) ≠ 0 := by
  let W : Set (J → Ink) :=
    {f | ∃ s, Switch d s ∧ ∀ j, (∑ x ∈ R j, s (b x)) = f j}
  have full : Full W := by
    constructor
    · rintro f g ⟨s,p,a⟩ ⟨r,q,k⟩
      refine ⟨s+r,fun i => ?_,fun j => ?_⟩
      · rcases p i with e|e <;> rcases q i with m|m <;> simp [e,m,twice]
      simp only [Pi.add_apply,sum_add_distrib,a,k]
    intro z
    obtain ⟨s,a⟩ := onto isol z
    have four : ∀ u v : Ink, u ≠ 0 → ∃ x y : Ink,
        (x = 0 ∨ x = u) ∧ (y = 0 ∨ y = u) ∧ x + rot y = v := by decide
    choose x y k using fun i => four _ (s i) (use i)
    refine ⟨fun j => ∑ v ∈ R j, x (b v),⟨x,fun i => (k i).1,fun _ => rfl⟩,
      fun j => ∑ v ∈ R j, y (b v),⟨y,fun i => (k i).2.1,fun _ => rfl⟩,fun j => ?_⟩
    rw [rot_sum,← sum_add_distrib,← a]
    exact sum_congr rfl fun v _ => (k (b v)).2.2
  obtain ⟨f,⟨s,h,k⟩,no⟩ := avoid univ full (fun j => ∑ v ∈ R j, c v) (by simp)
  refine ⟨s,h,fun j e => no j ?_⟩
  rw [sum_add_distrib,k] at e
  exact add_left_cancel (e.trans (twice _).symm)

omit [DecidableEq V] in
theorem keep_odd {A : Finset V} {s : I → Ink} {c : V → Ink}
    (h : OddAt A c)
    (swap : ∀ i ∈ A.image b, ∀ a : Ink,
      ((slice b A i).filter fun x => c x + s (b x) = a).card =
      ((slice b A i).filter fun x => c x = a).card) :
    OddAt A (fun x => c x + s (b x)) := by
  obtain ⟨a,n⟩ := h
  refine ⟨a,?_⟩
  have count (f : V → Ink) : (A.filter fun x => f x = a).card =
      ∑ i ∈ A.image b, ((slice b A i).filter fun x => f x = a).card := by
    simp only [card_filter,slice]
    exact (sum_fiberwise_of_maps_to (g := b) (fun x h => mem_image_of_mem _ h)
      (fun x => if f x = a then 1 else 0)).symm
  rwa [count,sum_congr rfl (fun i m => swap i m a),← count]

theorem pair_swap {c : V → Ink} (proper : Proper H b c)
    {A : Finset V} (sub : A ⊆ H) {i} (pair : (slice b A i).card = 2) :
    ∃ z : Ink, z ≠ 0 ∧ ∀ s : I → Ink, s i = 0 ∨ s i = z → ∀ a : Ink,
      ((slice b A i).filter fun x => c x + s (b x) = a).card =
      ((slice b A i).filter fun x => c x = a).card := by
  obtain ⟨x,y,n,e⟩ := card_eq_two.mp pair
  have l := mem_filter.mp (show x ∈ slice b A i by rw [e]; simp)
  have r := mem_filter.mp (show y ∈ slice b A i by rw [e]; simp)
  have diff := proper x (sub l.1) y (sub r.1) (l.2.trans r.2.symm) n
  refine ⟨c x + c y,fun h => diff (add_right_cancel (h.trans (twice _).symm)),?_⟩
  intro s k a
  rw [e,card_filter,card_filter,sum_pair n,sum_pair n,l.2,r.2]
  rcases k with k|k
  · simp [k]
  have eq : ∀ u v : Ink, u + (u+v) = v ∧ v + (u+v) = u := by decide
  rw [k,(eq _ _).1,(eq _ _).2,add_comm]

variable [Fintype V] [Fintype T] [Fintype J]

theorem mixed (start : ∃ c, Proper H b c) (sub : ∀ t, U t ⊆ H)
    (pos : ∀ t, (U t).Nonempty)
    (pairs : ∀ t i, touches b U i t → (slice b (U t) i).card = 2)
    (load : ∀ i, (univ.filter (touches b U i)).card ≤ 5)
    (isol : Isolate b R) :
    ∃ c, Proper H b c ∧ (∀ t, OddAt (U t) c) ∧ ∀ j, OddAt (R j) c := by
  classical
  obtain ⟨c,h,thin,odd⟩ := odd_colouring start sub pos pairs load
  let A (i) := (univ.filter (touches b U i)).filter fun t => ∑ x ∈ U t, c x = 0
  have localBit (i) : ∃ z : Ink, z ≠ 0 ∧ ∀ t ∈ A i, ∀ s : I → Ink,
      s i = 0 ∨ s i = z → ∀ a : Ink,
      ((slice b (U t) i).filter fun x => c x + s (b x) = a).card =
      ((slice b (U t) i).filter fun x => c x = a).card := by
    rcases (A i).eq_empty_or_nonempty with e|⟨t,m⟩
    · exact ⟨(1,0),by decide,by simp [e]⟩
    obtain ⟨z,n,k⟩ := pair_swap h (sub t) (pairs t i (mem_filter.mp (mem_filter.mp m).1).2)
    refine ⟨z,n,fun u l => ?_⟩
    have eq : u = t := card_le_one.mp (thin i) _ l _ m
    subst u
    exact k
  choose d n allow using localBit
  obtain ⟨s,p,done⟩ := solve isol d n c
  refine ⟨fun x => c x + s (b x),?_,?_,fun j => odd_of_sum (done j)⟩
  · intro x a y k e ne eq
    dsimp only at eq
    rw [e] at eq
    exact h _ a _ k e ne (add_right_cancel eq)
  intro t
  by_cases z : ∑ x ∈ U t, c x = 0
  · exact keep_odd (s := s) (b := b) (odd t) (fun i l =>
      allow _ t (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,l⟩,z⟩) s (p i))
  exact odd_of_sum (fun e => z ((shift_sum (pairs t) c s).symm.trans e))

end ThreeEdges.Rotate
