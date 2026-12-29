import SwingPairs
import Slots.Assignment

/-! # Let the original edges and the comparisons use the same places

Give an old edge half a place at each end. Give each of m rows
1/m at each of its two entries and the rest in a shared bin.
After rounding, at least two different rows have real places.
-/
namespace ThreeEdges.Slots
open Finset SimpleGraph BK9 BK9.V3
open scoped Classical
variable {n : ℕ} {V T : Type} [Fintype V] [Fintype T] [DecidableEq V] {H : Finset V}
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : T → Fin (n+2) → Finset V}

noncomputable def oldPairs (G : SimpleGraph V) (H : Finset V) :=
  (H.powersetCard 2).filter (CliqueOn G)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem old_iff {Q : Finset V} :
    Q ∈ oldPairs G H ↔ Q ⊆ H ∧ Q.card = 2 ∧ CliqueOn G Q := by
  simp [oldPairs,and_assoc]

omit [Fintype V] in
theorem through (x : V) (_a : x ∈ H) :
    ((oldPairs G H).attach.filter fun e => x ∈ e.val).card ≤ degIn G H x := by
  classical
  let A := (oldPairs G H).attach.filter fun e => x ∈ e.val
  have sub : A.image Subtype.val ⊆ (anchors G H x).image (fun y => ({x,y} : Finset V)) := by
    intro Q m
    obtain ⟨e,k,rfl⟩ := mem_image.mp m
    obtain ⟨s,n,cl⟩ := old_iff.mp e.property
    have b := (mem_filter.mp k).2
    obtain ⟨y,h⟩ := card_eq_one.mp (show (e.val.erase x).card = 1 by rw [card_erase_of_mem b,n])
    obtain ⟨ne,u⟩ := mem_erase.mp (h.ge (mem_singleton_self y))
    exact mem_image.mpr ⟨y,mem_anchors.mpr ⟨s u,cl _ b _ u ne.symm⟩,by rw [← h,insert_erase b]⟩
  have k := (card_le_card sub).trans card_image_le
  rwa [card_image_of_injective _ Subtype.val_injective] at k

def traffic (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V)
    (R : T → Fin (n+2) → Finset V) :=
  ∀ x ∈ H, (n+2) * degIn G H x + 2 * ∑ t, ∑ i, (if x ∈ R t i then 1 else 0) ≤ 4 * (n+2)

noncomputable def budget (n : ℕ) (V T : Type) : V ⊕ T → ℕ := Sum.elim (fun _ => 2) (fun _ => n)

noncomputable def pay (G : SimpleGraph V) (H : Finset V) (R : T → Fin (n+2) → Finset V) :
    (↥(oldPairs G H) ⊕ (T × Fin (n+2))) → V ⊕ T → ℕ :=
  Sum.elim (fun e => Sum.elim (fun x => if x ∈ e.val then n+2 else 0) (fun _ => 0))
    (fun a => Sum.elim (fun x => if x ∈ R a.1 a.2 then 2 else 0)
      (fun t => if t = a.1 then 2*n else 0))

theorem round_rows (sub : ∀ t i, R t i ⊆ H) (size : ∀ t i, (R t i).card = 2)
    (cap : traffic G H R) :
    ∃ f : (↥(oldPairs G H) ⊕ (T × Fin (n+2))) → BK9.V3.Slots.Slot (budget n V T),
      Function.Injective f ∧ ∀ e, 0 < pay G H R e (f e).1 := by
  classical
  apply BK9.V3.Slots.assign _ _ (by omega : 0 < 2 * (n+2))
  · rintro (e|⟨t,i⟩)
    · have h := (old_iff.mp e.property).2.1
      rw [Fintype.sum_sum_type]
      simp [pay,h]
    rw [Fintype.sum_sum_type]
    simp [pay,size]; omega
  rintro (x|t)
  · rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    by_cases a : x ∈ H
    · have l := through (G := G) x a
      have k := cap x a
      simp only [budget,pay,Sum.elim_inl,Sum.elim_inr]
      have one : (∑ e : ↥(oldPairs G H), if x ∈ e.val then n+2 else 0) ≤ (n+2) * degIn G H x := by
        rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
        exact Nat.mul_le_mul_left (n+2) l
      have two : (∑ t, ∑ i, if x ∈ R t i then 2 else 0) =
          2 * ∑ t, ∑ i, if x ∈ R t i then 1 else 0 := by simp only [mul_sum,mul_ite,mul_one,mul_zero]
      rw [two]
      omega
    have none (e : ↥(oldPairs G H)) : x ∉ e.val := fun k => a ((old_iff.mp e.property).1 k)
    have no (t i) : x ∉ R t i := fun k => a (sub _ _ k)
    simp [pay,none,no]
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [pay,budget,Sum.elim_inl,Sum.elim_inr,sum_const_zero,zero_add]
  rw [sum_comm]
  simp [sum_ite_eq]
  ring_nf
  omega


abbrev Bin (n : ℕ) (V T : Type) := BK9.V3.Slots.Slot (budget n V T)

def real (n : ℕ) (T : Type) (v : V × Bool) : Bin n V T :=
  ⟨Sum.inl v.1,if v.2 then ⟨1,by simp [budget]⟩ else ⟨0,by simp [budget]⟩⟩
omit [DecidableEq V] [Fintype V] [Fintype T] in
theorem lift_real {a : Bin n V T} {x : V} (h : a.1 = Sum.inl x) :
    ∃ v : V × Bool, v.1 = x ∧ real n T v = a := by
  obtain ⟨b,i⟩ := a
  change b = _ at h
  subst b
  change Fin 2 at i
  fin_cases i
  · exact ⟨(x,false),rfl,rfl⟩
  exact ⟨(x,true),rfl,rfl⟩

variable {E : Type}

structure Booking (P : E → Finset V) (R : T → Fin (n+2) → Finset V) where
  old : E → V × Bool
  in_old : ∀ e, (old e).1 ∈ P e
  old_inj : Function.Injective old
  row : T → Bool → Fin (n+2)
  diff : ∀ t, Function.Injective (row t)
  tail : T × Bool → V × Bool
  hit : ∀ p, (tail p).1 ∈ R p.1 (row p.1 p.2)
  inj : Function.Injective tail
  free : ∀ e p, old e ≠ tail p

omit [Fintype V] [Fintype T] in
theorem unpack {P : E → Finset V}
    (f : (E ⊕ (T × Fin (n+2))) → Bin n V T) (inj : Function.Injective f)
    (single : ∀ e, ∃ x ∈ P e, (f (.inl e)).1 = Sum.inl x)
    (pair : ∀ t i, (∃ x ∈ R t i, (f (.inr (t,i))).1 = Sum.inl x) ∨
      (f (.inr (t,i))).1 = Sum.inr t) : Nonempty (Booking P R) := by
  classical
  have left (e : E) : ∃ v : V × Bool, v.1 ∈ P e ∧
      real n T v = f (.inl e) := by
    obtain ⟨x,m,g⟩ := single e
    obtain ⟨v,rfl,a⟩ := lift_real g
    exact ⟨v,m,a⟩
  have right (t : T) : ∃ j : Bool → Fin (n+2), Function.Injective j ∧
      ∀ i, ∃ v : V × Bool, v.1 ∈ R t (j i) ∧ real n T v = f (.inr (t,j i)) := by
    let A := univ.filter fun i => (f (.inr (t,i))).1 = Sum.inr t
    have one : A.card ≤ n := by
      let embed : Fin n → Bin n V T := fun a => ⟨Sum.inr t,a⟩
      let U := univ.image embed
      have ss : A.image (fun i => f (.inr (t,i))) ⊆ U := by
        intro b m
        obtain ⟨i,h,rfl⟩ := mem_image.mp m
        have k := (mem_filter.mp h).2
        generalize f (.inr (t,i)) = z at k ⊢
        obtain ⟨p,l⟩ := z
        change p = Sum.inr t at k
        subst p
        exact mem_image.mpr ⟨l,mem_univ _,rfl⟩
      have uniq : Function.Injective (fun i => f (.inr (t,i))) :=
        fun _ _ h => congrArg Prod.snd (Sum.inr.inj (inj h))
      have le := (card_le_card ss).trans (show U.card ≤ n by
        unfold U
        exact (card_image_le (f := embed)).trans (by simp))
      rwa [card_image_of_injective _ uniq] at le
    have large : 1 < ((univ : Finset (Fin (n+2))) \ A).card := by
      rw [card_sdiff_of_subset (subset_univ A),card_univ,Fintype.card_fin]; omega
    obtain ⟨i,a,k,b,ne⟩ := one_lt_card.mp large
    let j : Bool → Fin (n+2) := fun r => if r then i else k
    have out (r) : j r ∉ A := by
      cases r
      · exact (mem_sdiff.mp b).2
      exact (mem_sdiff.mp a).2
    refine ⟨j,fun u v => ?_,fun r => ?_⟩
    · cases u <;> cases v <;> simp [j,ne,ne.symm]
    obtain ⟨x,m,g⟩ := (pair t (j r)).resolve_right fun g =>
      out r (mem_filter.mpr ⟨mem_univ _,g⟩)
    obtain ⟨v,rfl,l⟩ := lift_real g
    exact ⟨v,m,l⟩
  choose old inside lo using left
  choose row diff m using right
  choose tail hit hi using (fun p : T × Bool => m p.1 p.2)
  refine ⟨old,inside,?_,row,diff,tail,hit,?_,?_⟩
  · intro e d eq
    exact Sum.inl.inj (inj ((lo e).symm.trans (by rw [eq,lo])))
  · rintro ⟨t,i⟩ ⟨u,k⟩ eq
    have same := Sum.inr.inj (inj (((hi (t,i)).symm.trans (congrArg (real n T) eq)).trans (hi (u,k))))
    have a : t = u := congrArg Prod.fst same
    subst u
    exact Prod.ext rfl (diff t (congrArg Prod.snd same))
  intro e p m
  cases inj (((lo e).symm.trans (congrArg (real n T) m)).trans (hi p))

abbrev Reservation (G : SimpleGraph V) (H : Finset V) (R : T → Fin (n+2) → Finset V) :=
  Booking (fun e : ↥(oldPairs G H) => e.val) R

theorem reserve (sub : ∀ t i, R t i ⊆ H) (size : ∀ t i, (R t i).card = 2)
    (cap : traffic G H R) : Nonempty (Reservation G H R) := by
  classical
  obtain ⟨f,inj,ok⟩ := round_rows sub size cap
  refine unpack f inj ?_ ?_
  · intro e
    have h := ok (.inl e)
    cases g : (f (.inl e)).1 with
    | inl x => exact ⟨x,by by_contra n; simp [g,pay,n] at h,rfl⟩
    | inr t => simp [g,pay] at h
  intro t i
  have h := ok (.inr (t,i))
  cases g : (f (.inr (t,i))).1 with
  | inl x => exact Or.inl ⟨x,by by_contra n; simp [g,pay,n] at h,rfl⟩
  | inr u =>
    have e : u = t := by by_contra n; simp [g,pay,n] at h
    exact Or.inr (congrArg _ e)

end ThreeEdges.Slots
