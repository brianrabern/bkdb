import PathFork
import MixedHall

/-! # One tail from each of two groups -/
namespace ThreeEdges.Slots
open Finset SimpleGraph BK9 BK9.V3
open scoped Classical
variable {V E T : Type} [Fintype V] [Fintype T] [Fintype E] [DecidableEq V]
  {H : Finset V} {P : E → Finset V} {R : T → Bool → Finset V}
  {w : E → V → ℕ} {r : T → Bool → V → ℕ} {q : ℕ}

def Can (H : Finset V) (x y : V) (good : (V → ℕ) → Prop) :=
  ∃ m : Bool, ∃ u ∈ H, ∃ v ∈ H, (m = true → u ≠ v) ∧
    u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y ∧ ∀ c, (∀ z ∈ H, c z < 4) →
      Layout.Won m x y u v c → good c

theorem groups (pos : 0 < q) (inc : ∀ e, P e ⊆ H) (large : ∀ e, 2 ≤ (P e).card)
    (sub : ∀ t i, R t i ⊆ H) (apart : ∀ t, Disjoint (R t false) (R t true))
    (pays : ∀ e, q ≤ ∑ x ∈ P e, w e x) (both : ∀ t i, q ≤ ∑ x ∈ R t i, r t i x)
    (cap : ∀ x ∈ H, (∑ e, w e x) + (∑ t, ∑ i, r t i x) ≤ 2*q)
    (slack : ∀ W ⊆ H, W.card = 5 → ∃ x ∈ W, Load P w W x < 2*q)
    {good : T → (V → ℕ) → Prop}
    (meet : ∀ t, ∀ x ∈ R t false, ∀ y ∈ R t true, Can H x y (good t)) :
    ∃ c : V → ℕ, (∀ x ∈ H, c x < 4) ∧
      (∀ e, ∃ x ∈ P e, ∃ y ∈ P e, c x ≠ c y) ∧ ∀ t, good t c := by
  classical
  have free := rigid pays (fun x a => (Nat.le_add_right ..).trans (cap x a)) slack
  let pay : E ⊕ (T × Bool) → V → ℕ :=
    Sum.elim (fun e x => if x ∈ P e then w e x else 0)
      (fun a x => if x ∈ R a.1 a.2 then r a.1 a.2 x else 0)
  have demand (a) : q ≤ ∑ b, pay a b := by
    rcases a with e|⟨t,i⟩
    · simpa [pay,← sum_filter] using pays e
    simpa [pay,← sum_filter] using both t i
  have bound (x) : ∑ a, pay a x ≤ 2*q := by
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    simp only [pay,Sum.elim_inl,Sum.elim_inr]
    by_cases a : x ∈ H
    · refine le_trans ?_ (cap x a)
      exact Nat.add_le_add (sum_le_sum fun _ _ => by split <;> omega)
        (sum_le_sum fun _ _ => sum_le_sum fun _ _ => by split <;> omega)
    have no (e) : x ∉ P e := fun m => a (inc _ m)
    have none (t i) : x ∉ R t i := fun m => a (sub _ _ m)
    simp [no,none]
  obtain ⟨f,inj,ok⟩ := BK9.V3.Slots.assign (fun _ => 2) pay pos demand bound
  let slot := fun a => ((f a).1,decide ((f a).2 = 1))
  have uni : Function.Injective slot := by
    intro a b h
    apply inj
    have l := congrArg Prod.fst h
    have e := congrArg Prod.snd h
    apply Sigma.ext l
    change HEq (α := Fin 2) (f a).2 (f b).2
    change decide ((f a).2 = 1) = decide ((f b).2 = 1) at e
    have one : ∀ i j : Fin 2, decide (i = 1) = decide (j = 1) → i = j := by decide
    exact heq_of_eq (one _ _ e)
  have left (e) : (slot (.inl e)).1 ∈ P e := by
    have h := ok (.inl e)
    by_contra n
    simp [slot] at n
    simp [pay,n] at h
  have right (t i) : (slot (.inr (t,i))).1 ∈ R t i := by
    have h := ok (.inr (t,i))
    by_contra n
    simp [slot] at n
    simp [pay,n] at h
  let b : Booking (n := 0) P (fun _ : T => fun _ => H) :=
    ⟨fun e => slot (.inl e),left,fun _ _ e => Sum.inl.inj (uni e),
      fun _ i => if i then 1 else 0,fun _ i k => by cases i <;> cases k <;> decide,
      fun p => slot (.inr p),fun p => sub _ _ (right p.1 p.2),
      fun _ _ e => Sum.inr.inj (uni e),fun _ _ e => by cases uni e⟩
  choose mode u hu v hv ne ux uy vx vy win using
    fun t => meet t _ (right t false) _ (right t true)
  obtain ⟨a,p,h⟩ := b.aim large free
  obtain ⟨L,l,z,_⟩ := b.build p (fun j => if j.2 then v j.1 else u j.1) H
  have tails (j i) : (L.tail (j,i)).1 ∈ R j i := by rw [l];exact right _ _
  obtain ⟨c,_,k,proper,all⟩ := L.solve mode (empty_subset H) (c₀ := fun _ => 0)
    (by simp) (by simp) (by simp) (fun W s k j => h W s ⟨k,j⟩)
    (fun j m i => by rw [z];cases i;exact (ne j m).symm;exact ne j m)
    (fun j i r => by rw [l,z];cases i <;> cases r;exact ux j;exact uy j;exact vx j;exact vy j)
    (fun j e => Finset.disjoint_left.mp (apart j) (tails j false) (e.symm ▸ tails j true))
    (fun j i => sub _ _ (tails j i)) (fun j i => by rw [z];cases i;exact hu j;exact hv j)
  refine ⟨c,k,fun e => ?_,fun t => win t c k ?_⟩
  · obtain ⟨m,n⟩ := p.1 e
    exact ⟨_,b.in_old e,_,m,proper _ (inc _ (b.in_old e)) _ (inc _ m)
      ⟨n.symm,.inl ⟨(b.old e).2,rfl⟩⟩⟩
  have j := all t
  rw [l,z] at j
  exact j

end ThreeEdges.Slots
