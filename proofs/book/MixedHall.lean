import MixedSlots

/-! # Rounding a mixture of sets and row comparisons -/
namespace ThreeEdges.Slots
open Finset SimpleGraph BK9 BK9.V3
open scoped Classical
variable {V E T : Type} [Fintype V] [Fintype T] [Fintype E] [DecidableEq V]
  {n : ℕ} {H W : Finset V} {P : E → Finset V} {R : T → Fin (n+2) → Finset V}
  {w : E → V → ℕ}

def Load (P : E → Finset V) (w : E → V → ℕ) (W : Finset V) (x : V) :=
  ∑ e, if P e ⊆ W then w e x else 0

/- A single strict inequality on each five rules out ten fixed pairs. -/
omit [Fintype V] in
theorem rigid {q : ℕ}
    (pays : ∀ e, q ≤ ∑ x ∈ P e, w e x)
    (cap : ∀ x ∈ H, ∑ e, w e x ≤ 2*q)
    (slack : ∀ W ⊆ H, W.card = 5 → ∃ x ∈ W, Load P w W x < 2*q) :
    RigidFree H P := by
  classical
  intro W i k
  by_contra! no
  choose j h using fun z : ↥(W.powersetCard 2) => no z.val z.property
  have inj : Function.Injective j := fun a b eq =>
    Subtype.ext ((h a).symm.trans ((congrArg P eq).trans (h b)))
  have total (z : ↥(W.powersetCard 2)) : q ≤ ∑ x ∈ W, w (j z) x := by
    have s := (mem_powersetCard.mp z.property).1
    rw [← h z] at s
    exact (pays _).trans (sum_le_sum_of_subset s)
  have bound (x) (_m : x ∈ W) : (∑ z, w (j z) x) ≤ Load P w W x := by
    let D := univ.filter fun e => P e ⊆ W
    have sub : univ.image j ⊆ D := by
      intro e a
      obtain ⟨z,_,rfl⟩ := mem_image.mp a
      exact mem_filter.mpr ⟨mem_univ _,by rw [h];exact (mem_powersetCard.mp z.property).1⟩
    unfold Load
    rw [← sum_filter]
    have h := sum_le_sum_of_subset (f := fun e => w e x) sub
    rwa [sum_image inj.injOn] at h
  have le (x) (m : x ∈ W) : Load P w W x ≤ 2*q :=
    (sum_le_sum (fun e _ => show (if P e ⊆ W then w e x else 0) ≤ w e x by split <;> omega)).trans
      (cap _ (i m))
  have b := sum_le_sum (s := univ) (fun z _ => total z)
  have l := (sum_le_sum bound).trans_lt (sum_lt_sum le (slack W i k))
  rw [sum_comm,sum_const,smul_eq_mul,card_univ,Fintype.card_coe,card_powersetCard,k] at b
  rw [sum_const,smul_eq_mul,k] at l
  rw [show Nat.choose 5 2 = 10 by decide] at b
  exact (show ¬10*q < 5*(2*q) by omega) (b.trans_lt l)

theorem weighted (inc : ∀ e, P e ⊆ H) (large : ∀ e, 2 ≤ (P e).card)
    (sub : ∀ t i, R t i ⊆ H) (size : ∀ t i, (R t i).card = 2)
    (dis : ∀ t i j, i ≠ j → Disjoint (R t i) (R t j))
    (pays : ∀ e, 2*(n+2) ≤ ∑ x ∈ P e, w e x)
    (cap : ∀ x ∈ H, (∑ e, w e x) + (∑ t, ∑ i, if x ∈ R t i then 2 else 0) ≤ 4*(n+2))
    (slack : ∀ W ⊆ H, W.card = 5 → ∃ x ∈ W, Load P w W x < 4*(n+2)) :
    ∃ c : V → ℕ, (∀ x ∈ H, c x < 4) ∧ Booking.Satisfies P R c := by
  classical
  have free := rigid pays (fun x a => by have := cap x a;omega) (by simpa [← Nat.mul_assoc] using slack)
  let pay : E ⊕ (T × Fin (n+2)) → V ⊕ T → ℕ :=
    Sum.elim (fun e => Sum.elim (fun x => if x ∈ P e then w e x else 0) (fun _ => 0))
      (fun a => Sum.elim (fun x => if x ∈ R a.1 a.2 then 2 else 0)
        (fun t => if t = a.1 then 2*n else 0))
  have demand (a) : 2*(n+2) ≤ ∑ b, pay a b := by
    rw [Fintype.sum_sum_type]
    rcases a with e|⟨t,i⟩
    · simpa [pay,← sum_filter] using pays e
    simp [pay,size];omega
  have bound (b) : ∑ a, pay a b ≤ budget n V T b * (2*(n+2)) := by
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    rcases b with x|t
    · by_cases a : x ∈ H
      · simp only [pay,budget,Sum.elim_inl,Sum.elim_inr]
        have h : (∑ e, if x ∈ P e then w e x else 0) ≤ ∑ e, w e x :=
          sum_le_sum fun e _ => by split <;> omega
        have := cap x a
        omega
      have no (e) : x ∉ P e := fun m => a (inc _ m)
      have none (t i) : x ∉ R t i := fun m => a (sub _ _ m)
      simp [pay,no,none]
    simp only [pay,budget,Sum.elim_inl,Sum.elim_inr,sum_const_zero,zero_add]
    rw [sum_comm]
    simp [sum_ite_eq]
    ring_nf; omega
  obtain ⟨f,inj,ok⟩ := BK9.V3.Slots.assign _ _ (by omega : 0 < 2*(n+2)) demand bound
  suffices Nonempty (Booking P R) by
    obtain ⟨r⟩ := this
    exact r.colour inc large free sub size dis
  refine unpack f inj ?_ ?_
  · intro e
    have h := ok (.inl e)
    cases g : (f (.inl e)).1 with
    | inl x => exact ⟨x,by by_contra o; simp [g,pay,o] at h,rfl⟩
    | inr t => simp [g,pay] at h
  intro t i
  have h := ok (.inr (t,i))
  cases g : (f (.inr (t,i))).1 with
  | inl x => exact Or.inl ⟨x,by by_contra o; simp [g,pay,o] at h,rfl⟩
  | inr u =>
    have e : u = t := by by_contra o; simp [g,pay,o] at h
    exact Or.inr (congrArg _ e)

end ThreeEdges.Slots
