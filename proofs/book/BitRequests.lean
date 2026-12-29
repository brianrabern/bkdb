import FourOffers

/-! # Two private switches suffice

To satisfy one request, set a private switch and at most one other
switch. If the second switch belongs to another request, do that one
next. At most one pending request ever needs priority.
-/
namespace ThreeEdges.Bits
open Finset BK9.V3
variable {T V : Type} [DecidableEq V]

def Can (P : (V → Bool) → Prop) (x : V) : Prop :=
  ∃ y, y ≠ x ∧ ∀ a : Bool, ∃ b : Bool, ∀ f : V → Bool, f x = b → f y = a → P f

theorem freeze (P : T → (V → Bool) → Prop) (own : T × Bool → V)
    (inj : Function.Injective own)
    (s : Finset T) (used : V → Prop) (c : V → Bool)
    (ok : ∀ e, ¬used (own e) → Can (P e.1) (own e))
    (one : ∀ e d, e.1 ∈ s → d.1 ∈ s → used (own e) → used (own d) → e = d) :
    ∃ f : V → Bool, (∀ v, used v → f v = c v) ∧ ∀ t ∈ s, P t f := by
  classical
  induction s using Finset.strongInductionOn generalizing used c with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|pos
    · exact ⟨c,by simp⟩
    have pick : ∃ e : T × Bool, e.1 ∈ s ∧ ¬used (own e) ∧
        ∀ d : T × Bool, d.1 ∈ s.erase e.1 → ¬used (own d) := by
      by_cases k : ∃ e : T × Bool, e.1 ∈ s ∧ used (own e)
      · obtain ⟨⟨t,i⟩,a,b⟩ := k
        refine ⟨(t,!i),a,fun r => ?_,fun d m h => ?_⟩
        · have := congrArg Prod.snd (one (t,i) (t,!i) a a b r)
          cases i <;> contradiction
        have z := congrArg Prod.fst (one d (t,i) (mem_erase.mp m).2 a h b)
        exact (mem_erase.mp m).1 z
      obtain ⟨t,a⟩ := pos
      exact ⟨(t,false),a,fun h => k ⟨_,a,h⟩,fun d m h => k ⟨d,(mem_erase.mp m).2,h⟩⟩
    obtain ⟨e,a,fresh,rest⟩ := pick
    obtain ⟨y,ne,rule⟩ := ok e fresh
    obtain ⟨b,works⟩ := rule (c y)
    let D := fun v => used v ∨ v = own e ∨ v = y
    let g := Function.update c (own e) b
    have eq (d : T × Bool) (m : d.1 ∈ s.erase e.1) (h : D (own d)) : own d = y :=
      ((h.resolve_left (rest d m)).resolve_left fun z =>
        (mem_erase.mp m).1 (congrArg Prod.fst (inj z)))
    obtain ⟨f,keep,done⟩ := ih _ (erase_ssubset a) D g (fun j h => ok j (fun k => h (.inl k)))
      (fun d j m n u v => inj ((eq d m u).trans (eq j n v).symm))
    refine ⟨f,fun v h => (keep v (.inl h)).trans (Function.update_of_ne
      (show v ≠ own e from fun z => fresh (z ▸ h)) _ _),?_⟩
    intro t ht
    by_cases k : t = e.1
    · subst t
      exact works f ((keep _ (.inr (.inl rfl))).trans (Function.update_self ..))
        ((keep _ (.inr (.inr rfl))).trans (Function.update_of_ne ne _ _))
    exact done t (mem_erase.mpr ⟨k,ht⟩)

/-- The initial exception lets us buy up to eleven missing half-units with
one dummy switch. A request assigned the dummy is processed first. -/
theorem switches [Fintype T] [Fintype V] (P : T → (V → Bool) → Prop) (w : T → V → ℕ)
    (loss : T → ℕ) (small : ∑ t, loss t ≤ 11)
    (pay : ∀ t, 12 ≤ (∑ v, w t v) + loss t) (cap : ∀ v, ∑ t, w t v ≤ 6)
    (ok : ∀ t v, 0 < w t v → Can (P t) v) : ∃ f, ∀ t, P t f := by
  classical
  let W := fun (e : T × Bool) v => w e.1 v
  let choices := fun e => insert (none : Option V) ((Slots.support W e).image some)
  have hall (A : Finset (T × Bool)) : A.card ≤ (A.biUnion choices).card := by
    rcases A.eq_empty_or_nonempty with rfl | ⟨e,he⟩
    · simp
    let B := A.biUnion (Slots.support W)
    have includeAll : insert (none : Option V) (B.image some) ⊆ A.biUnion choices := by
      refine insert_subset (mem_biUnion.mpr ⟨e,he,mem_insert_self ..⟩) ?_
      intro z h
      obtain ⟨v,u,rfl⟩ := mem_image.mp h
      obtain ⟨d,t,k⟩ := mem_biUnion.mp u
      exact mem_biUnion.mpr ⟨d,t,mem_insert_of_mem (mem_image_of_mem _ k)⟩
    apply le_trans _ (card_le_card includeAll)
    rw [card_insert_of_notMem (by simp),card_image_of_injective _ (Option.some_injective V)]
    have each (d) (i : d ∈ A) : 12 ≤ (∑ v ∈ B, W d v) + loss d.1 := by
      have eq : ∑ v ∈ B, W d v = ∑ v, W d v := by
        apply sum_subset (subset_univ _)
        intro v _ n
        by_contra k
        exact n (mem_biUnion.mpr ⟨d,i,mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero k⟩⟩)
      rw [eq]
      exact pay d.1
    have total := sum_le_sum each
    rw [sum_const,smul_eq_mul,sum_add_distrib,sum_comm] at total
    have col (v) (_ : v ∈ B) : ∑ d ∈ A, W d v ≤ 12 := by
      apply le_trans (sum_le_sum_of_subset (subset_univ A))
      rw [Fintype.sum_prod_type]
      simp [W,← mul_sum]
      have := cap v
      omega
    have up := sum_le_sum col
    rw [sum_const,smul_eq_mul] at up
    have extra := sum_le_sum_of_subset (f := fun d => loss d.1) (subset_univ A)
    rw [Fintype.sum_prod_type] at extra
    simp only [Fintype.sum_bool,sum_add_distrib] at extra
    omega
  obtain ⟨pick,unique,hit⟩ := (all_card_le_biUnion_card_iff_existsInjective' choices).mp hall
  let Q := fun t (f : Option V → Bool) => P t (fun v => f (some v))
  have step (e) (n : pick e ≠ none) : Can (Q e.1) (pick e) := by
    have u := (mem_insert.mp (hit e)).resolve_left n
    cases k : pick e with
    | none => contradiction
    | some x =>
      rw [k] at u
      obtain ⟨v,hv,eq⟩ := mem_image.mp u
      have vx := Option.some.inj eq
      subst v
      obtain ⟨y,ne,h⟩ := ok e.1 x (mem_filter.mp hv).2
      refine ⟨some y,by simpa using ne,fun a => ?_⟩
      obtain ⟨b,m⟩ := h a
      exact ⟨b,fun f => m (fun v => f (some v))⟩
  obtain ⟨f,_,h⟩ := freeze Q pick unique univ (fun v => v = none) (fun _ => false) step
    (fun _ _ _ _ a b => unique (a.trans b.symm))
  exact ⟨fun v => f (some v),fun t => h _ (mem_univ t)⟩

end ThreeEdges.Bits
