import BitForest

/-! # Counting trapped comparisons six units at a time -/
namespace ThreeEdges.Forest
open Finset
open scoped Classical
variable {V T : Type} [DecidableEq V] {A : Finset T} {P : Finset (Finset V)}
  {U : T → Finset V} {b : V → Bool}

def load (U : T → Finset V) (A : Finset T) (x : V) :=
  (A.filter (fun t => x ∈ U t)).card

def test (U : T → Finset V) (b : V → Bool) : T ⊕ Finset V → V → V → Prop :=
  Sum.elim (fun t x y => x ∈ U t ∧ y ∈ U t ∧ b x = b y)
    (fun Q x y => x ∈ Q ∧ y ∈ Q)

def slice (U : T → Finset V) (b : V → Bool) (t : T) (x : V) :=
  (U t).filter fun y => b y = b x

/-- A trapped low request reserves a total of six units, all on one
side of the split. Each trapped high group must still have six left. -/
structure Budget (U : T → Finset V) (A : Finset T) (P : Finset (Finset V))
    (b : V → Bool) : Prop where
  six : ∀ t ∈ A, (U t).card = 6
  dis : (↑P : Set (Finset V)).PairwiseDisjoint id
  big : ∀ Q ∈ P, 2 ≤ Q.card
  save : ∀ t ∈ A, ∀ x ∈ U t, ∃ w : V → ℕ,
    6 ≤ ∑ y ∈ slice U b t x, w y ∧
    (∀ y, load U A y + w y ≤ 6) ∧
    ∀ Q ∈ P, 6 + ∑ y ∈ Q, (load U A y + w y) ≤ 6 * Q.card

theorem room {C : Finset V} {a : V → ℕ}
    (dis : (↑P : Set (Finset V)).PairwiseDisjoint id)
    (sub : ∀ Q ∈ P, Q ⊆ C) (cap : ∀ y, a y ≤ 6)
    (ok : ∀ Q ∈ P, 6 + ∑ y ∈ Q, a y ≤ 6 * Q.card) :
    (∑ y ∈ C, a y) + 6 * P.card ≤ 6 * C.card := by
  let r := fun y => 6 - a y
  have eq (W : Finset V) : (∑ y ∈ W, a y) + (∑ y ∈ W, r y) = 6 * W.card := by
    rw [← sum_add_distrib,sum_congr rfl (show ∀ y ∈ W, a y + r y = 6 from
      fun y _ => Nat.add_sub_of_le (cap y)),sum_const,smul_eq_mul,mul_comm]
  have pay (Q) (h : Q ∈ P) : 6 ≤ ∑ y ∈ Q, r y := by have := eq Q;have := ok _ h;omega
  have inc : P.biUnion id ⊆ C := biUnion_subset.mpr sub
  have sum := sum_le_sum pay
  rw [sum_const,smul_eq_mul] at sum
  have low : 6 * P.card ≤ ∑ y ∈ P.biUnion id, r y := by
    rw [sum_biUnion dis,mul_comm];exact sum
  have := low.trans (sum_le_sum_of_subset inc)
  have := eq C
  omega

theorem class_count (h : Budget U A P b) (p : V → V) (z : V)
    (C : Finset V) (pos : C.Nonempty) (fiber : ∀ x, x ∈ C ↔ p x = z)
    {B : Finset T} {F : Finset (Finset V)}
    (sub : B ⊆ A) (sf : F ⊆ P)
    (fixed : ∀ t ∈ B, Closed (test U b) p (.inl t))
    (inside : ∀ Q ∈ F, Q ⊆ C) :
    (∑ y ∈ C, load U B y) + 6 * F.card + 6 ≤ 6 * C.card := by
  have dis := h.dis.subset (show (↑F : Set (Finset V)) ⊆ ↑P from by exact_mod_cast sf)
  by_cases ex : ∃ y ∈ C, 0 < load U B y
  · obtain ⟨x,i,k⟩ := ex
    obtain ⟨t,l⟩ := card_pos.mp k
    obtain ⟨m,n⟩ := mem_filter.mp l
    obtain ⟨w,pay,cap,q⟩ := h.save t (sub m) x n
    have inc : slice U b t x ⊆ C := by
      intro y e
      obtain ⟨u,v⟩ := mem_filter.mp e
      exact (fiber y).mpr ((fixed t m y x ⟨u,n,v⟩).trans ((fiber x).mp i))
    have k := room dis inside cap (fun _ e => q _ (sf e))
    rw [sum_add_distrib] at k
    have := pay.trans (sum_le_sum_of_subset inc)
    have le : (∑ y ∈ C, load U B y) ≤ ∑ y ∈ C, load U A y :=
      sum_le_sum fun _ _ => card_le_card (filter_subset_filter _ sub)
    omega
  push Not at ex
  rw [sum_eq_zero (fun y i => Nat.eq_zero_of_le_zero (ex y i))]
  have inc : F.biUnion id ⊆ C := biUnion_subset.mpr inside
  have k := card_le_card inc
  rw [card_biUnion dis] at k
  have t := (sum_le_sum (s := F) fun Q e => h.big Q (sf e)).trans k
  rw [sum_const,smul_eq_mul] at t
  have := card_pos.mpr pos
  omega

variable [Fintype V] [Nonempty V]

theorem Budget.fits (h : Budget U A P b) : Fits (A.disjSum P) (test U b) := by
  classical
  intro p
  let B := A.filter fun t => Closed (test U b) p (.inl t)
  let E := P.filter fun Q => Closed (test U b) p (.inr Q)
  have eq : (A.disjSum P).filter (Closed (test U b) p) = B.disjSum E := by
    ext a
    cases a <;> simp [B,E]
  rw [eq,card_disjSum]
  let I := univ.image p
  let C (z : V) := univ.filter fun x => p x = z
  have nz (Q) (a : Q ∈ E) : Q.Nonempty := card_pos.mp (by
    have := h.big Q (mem_filter.mp a).1;omega)
  let key := fun Q => if e : Q ∈ E then p (nz Q e).choose else Classical.arbitrary V
  have each (z) (a : z ∈ I) :
      (∑ y ∈ C z, load U B y) + 6 * (E.filter (fun Q => key Q = z)).card + 6 ≤
        6 * (C z).card := by
    obtain ⟨v,_,e⟩ := mem_image.mp a
    have pos : (C z).Nonempty := ⟨v,mem_filter.mpr ⟨mem_univ _,e⟩⟩
    apply class_count h p z _ pos (by simp [C]) (filter_subset ..)
      ((filter_subset ..).trans (filter_subset ..)) (fun _ m => (mem_filter.mp m).2)
    intro Q m x i
    obtain ⟨r,s⟩ := mem_filter.mp m
    rw [show key Q = p (nz Q r).choose from dite_eq_left r] at s
    exact mem_filter.mpr ⟨mem_univ _,((mem_filter.mp r).2 x _
      ⟨i,(nz Q r).choose_spec⟩).trans s⟩
  have total := sum_le_sum each
  have all (x : V) (_ : x ∈ univ) : p x ∈ I := mem_image_of_mem _ (mem_univ _)
  have part (f : V → ℕ) : ∑ z ∈ I, ∑ y ∈ C z, f y = ∑ y, f y :=
    sum_fiberwise_of_maps_to all f
  have size : ∑ z ∈ I, (C z).card = Fintype.card V := by
    simpa using part (fun _ => 1)
  have epart : ∑ z ∈ I, (E.filter (fun Q => key Q = z)).card = E.card := by
    have maps (Q) (a : Q ∈ E) : key Q ∈ I := by
      rw [show key Q = p (nz Q a).choose from dite_eq_left a]
      exact all _ (mem_univ _)
    simpa using sum_fiberwise_of_maps_to maps (fun _ => (1 : ℕ))
  have l : ∑ y, load U B y = B.card * 6 := by
    simp only [load,card_filter]
    rw [sum_comm]
    have k (t) (m : t ∈ B) : (∑ y, if y ∈ U t then 1 else 0) = 6 := by
      rw [← card_filter,show univ.filter (· ∈ U t) = U t by ext;simp]
      exact h.six _ (mem_filter.mp m).1
    rw [sum_congr rfl k,sum_const,smul_eq_mul]
  rw [sum_add_distrib,sum_add_distrib,part,l,← mul_sum,epart,sum_const,smul_eq_mul,
    ← mul_sum,size] at total
  change _ ≤ Fintype.card V - I.card
  omega

theorem Budget.colour (h : Budget U A P b) :
    ∃ f : V → Bool, (∀ Q ∈ P, ∃ x ∈ Q, ∃ y ∈ Q, f x ≠ f y) ∧
      ∀ t ∈ A, ∃ x ∈ U t, ∃ y ∈ U t, b x = b y ∧ f x ≠ f y := by
  obtain ⟨f,g⟩ := solve h.fits (fun _ _ _ => true)
  have ne (x y) : (f x ^^ f y) = true → f x ≠ f y := by intro e k;simp [k] at e
  refine ⟨f,fun Q q => ?_,fun t u => ?_⟩
  · obtain ⟨x,y,⟨l,r⟩,e⟩ := g _ (inr_mem_disjSum.mpr q)
    exact ⟨x,l,y,r,ne x y e⟩
  obtain ⟨x,y,⟨l,r,n⟩,e⟩ := g _ (inl_mem_disjSum.mpr u)
  exact ⟨x,l,y,r,n,ne x y e⟩

end ThreeEdges.Forest
