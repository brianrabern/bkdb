/-
A size-first minimum (3,3,2) partition exists, and its left-out vertex fits a 3-part.
Core Lean 4 (no Mathlib).

* `Enum`              a list without repetition that contains every element: finiteness.
* `Enum.emb_of_cnt_le`, `Enum.cnt_le_of_emb`
                      for an enumerated type, `Emb A B` is `|A| ≤ |B|`.
* `Enum.dfin`         an enumerated type is Dedekind finite (`DFin`, the form the exchange
                      lemmas use).
* `exists_isMin`      if there is a partition at all, there is a size-first minimum one.
* `partOfColouring`   an 8-colouring of the graph minus the edges at `v` is a partition with
                      `v` left out.
* `glue8`             three properly coloured sets (3, 3, 2 colours) that cover the graph give an
                      8-colouring.
* `start_fits`        in a graph with maximum degree at most 9 and no 8-colouring, the left-out
                      vertex of any (3,3,2) partition has at most three neighbours in one of the
                      two 3-parts.  (It has at least 3, 3, 2 neighbours in the parts, else the
                      graph is 8-colourable; 4 + 4 + 2 > 9.)
* `locOf`             the position function of a partition, with the left-out vertex placed in
                      the part `q`.
-/
import BK.Exchange
import BK.K6Statement

namespace BK

open Classical

/-! ### Finiteness -/

/-- A list without repetition that contains every element of the type. -/
structure Enum (α : Type) where
  all : List α
  nodup : all.Nodup
  mem : ∀ a, a ∈ all

/-- The number of elements that satisfy `A`. -/
noncomputable def Enum.cnt {α : Type} (E : Enum α) (A : α → Prop) : Nat :=
  (E.all.filter (fun a => decide (A a))).length

theorem length_le_of_nodup_subset {α : Type} :
    ∀ (l1 l2 : List α), l1.Nodup → (∀ a, a ∈ l1 → a ∈ l2) → l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l1, l2, hnd, hsub => by
    have ha : a ∈ l2 := hsub a (by simp)
    have hnd' := List.nodup_cons.mp hnd
    have ih := length_le_of_nodup_subset l1 (l2.erase a) hnd'.2 (by
      intro x hx
      have hxa : x ≠ a := fun e => hnd'.1 (e ▸ hx)
      exact (List.mem_erase_of_ne hxa).mpr (hsub x (List.mem_cons_of_mem _ hx)))
    have hlen := List.length_erase_of_mem ha
    have hpos : 0 < l2.length := List.length_pos_iff_exists_mem.mpr ⟨a, ha⟩
    simp only [List.length_cons]
    omega

/-- A list without repetition inside a list that is no longer contains all of it. -/
theorem subset_of_nodup_length {α : Type} (l1 l2 : List α) (hnd : l1.Nodup)
    (hsub : ∀ a, a ∈ l1 → a ∈ l2) (hlen : l2.length ≤ l1.length) : ∀ b, b ∈ l2 → b ∈ l1 := by
  intro b hb
  apply Classical.byContradiction
  intro hnb
  have h := length_le_of_nodup_subset l1 (l2.erase b) hnd (by
    intro x hx
    have hxb : x ≠ b := fun e => hnb (e ▸ hx)
    exact (List.mem_erase_of_ne hxb).mpr (hsub x hx))
  have hl := List.length_erase_of_mem hb
  have hpos : 0 < l2.length := List.length_pos_iff_exists_mem.mpr ⟨b, hb⟩
  omega

theorem emb_of_lists {α : Type} : ∀ (la lb : List α), la.Nodup → lb.Nodup →
    la.length ≤ lb.length →
    ∃ f : α → α, (∀ a, a ∈ la → f a ∈ lb) ∧ (∀ a a', a ∈ la → a' ∈ la → f a = f a' → a = a')
  | [], _, _, _, _ =>
    ⟨fun a => a, fun a h => absurd h (by simp), fun a _ h => absurd h (by simp)⟩
  | _ :: _, [], _, _, h => absurd h (by simp)
  | a :: la, b :: lb, hna, hnb, h => by
    have hna' := List.nodup_cons.mp hna
    have hnb' := List.nodup_cons.mp hnb
    obtain ⟨f, hf, hinj⟩ := emb_of_lists la lb hna'.2 hnb'.2 (by simpa using h)
    have key : ∀ z, z ∈ a :: la → z ≠ a → z ∈ la := by
      intro z hz hza
      rcases List.mem_cons.mp hz with e | e
      · exact absurd e hza
      · exact e
    refine ⟨fun x => if x = a then b else f x, ?_, ?_⟩
    · intro x hx
      show (if x = a then b else f x) ∈ b :: lb
      by_cases hxa : x = a
      · rw [if_pos hxa]
        simp
      · rw [if_neg hxa]
        exact List.mem_cons_of_mem _ (hf x (key x hx hxa))
    · intro x y hx hy hxy
      have hxy' : (if x = a then b else f x) = (if y = a then b else f y) := hxy
      by_cases hxa : x = a
      · by_cases hya : y = a
        · rw [hxa, hya]
        · rw [if_pos hxa, if_neg hya] at hxy'
          exact absurd (hxy' ▸ hf y (key y hy hya)) hnb'.1
      · by_cases hya : y = a
        · rw [if_neg hxa, if_pos hya] at hxy'
          exact absurd (hxy' ▸ hf x (key x hx hxa)) hnb'.1
        · rw [if_neg hxa, if_neg hya] at hxy'
          exact hinj x y (key x hx hxa) (key y hy hya) hxy'

theorem Enum.mem_filter {α : Type} (E : Enum α) (A : α → Prop) (a : α) :
    a ∈ E.all.filter (fun a => decide (A a)) ↔ A a := by
  rw [List.mem_filter]
  constructor
  · intro h
    exact of_decide_eq_true h.2
  · intro h
    exact ⟨E.mem a, decide_eq_true h⟩

theorem Enum.nodup_filter {α : Type} (E : Enum α) (A : α → Prop) :
    (E.all.filter (fun a => decide (A a))).Nodup :=
  List.Nodup.sublist List.filter_sublist E.nodup

/-- `|A| ≤ |B|` gives an injection of `A` into `B`. -/
theorem Enum.emb_of_cnt_le {α : Type} (E : Enum α) (A B : α → Prop) (h : E.cnt A ≤ E.cnt B) :
    Emb A B := by
  obtain ⟨f, hf, hinj⟩ := emb_of_lists _ _ (E.nodup_filter A) (E.nodup_filter B) h
  refine ⟨f, ?_, ?_⟩
  · intro a ha
    exact (E.mem_filter B _).mp (hf a ((E.mem_filter A a).mpr ha))
  · intro a a' ha ha' e
    exact hinj a a' ((E.mem_filter A a).mpr ha) ((E.mem_filter A a').mpr ha') e

theorem nodup_map_on {α : Type} (f : α → α) (l : List α) (hnd : l.Nodup)
    (hinj : ∀ a a', a ∈ l → a' ∈ l → f a = f a' → a = a') : (l.map f).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ hnd
  intro a b ha hb hab h
  exact hab (hinj a b ha hb h)

/-- An injection of `A` into `B` gives `|A| ≤ |B|`. -/
theorem Enum.cnt_le_of_emb {α : Type} (E : Enum α) (A B : α → Prop) (h : Emb A B) :
    E.cnt A ≤ E.cnt B := by
  obtain ⟨f, hf, hinj⟩ := h
  have hnd := nodup_map_on f _ (E.nodup_filter A) (fun a a' ha ha' e =>
    hinj a a' ((E.mem_filter A a).mp ha) ((E.mem_filter A a').mp ha') e)
  have hsub : ∀ x, x ∈ (E.all.filter (fun a => decide (A a))).map f →
      x ∈ E.all.filter (fun a => decide (B a)) := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact (E.mem_filter B _).mpr (hf a ((E.mem_filter A a).mp ha))
  have hle := length_le_of_nodup_subset _ _ hnd hsub
  rw [List.length_map] at hle
  exact hle

/-- An enumerated type is Dedekind finite. -/
theorem Enum.dfin {α : Type} (E : Enum α) : DFin α := by
  intro A f hf hinj b hb
  have hnd := nodup_map_on f _ (E.nodup_filter A) (fun a a' ha ha' e =>
    hinj a a' ((E.mem_filter A a).mp ha) ((E.mem_filter A a').mp ha') e)
  have hsub : ∀ x, x ∈ (E.all.filter (fun a => decide (A a))).map f →
      x ∈ E.all.filter (fun a => decide (A a)) := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact (E.mem_filter A _).mpr (hf a ((E.mem_filter A a).mp ha))
  have hall := subset_of_nodup_length _ _ hnd hsub (by rw [List.length_map]; exact Nat.le_refl _)
    b ((E.mem_filter A b).mpr hb)
  obtain ⟨a, ha, e⟩ := List.mem_map.mp hall
  exact ⟨a, (E.mem_filter A a).mp ha, e⟩

/-- The vertices `0, …, n − 1`. -/
def enumFin (n : Nat) : Enum (Fin n) where
  all := List.finRange n
  nodup := List.nodup_finRange n
  mem := List.mem_finRange

/-- Pairs. -/
def Enum.prod {α β : Type} (E : Enum α) (F : Enum β) : Enum (α × β) where
  all := E.all.flatMap (fun a => F.all.map (fun b => (a, b)))
  nodup := by
    rw [List.Nodup, List.pairwise_flatMap]
    refine ⟨?_, ?_⟩
    · intro a _
      rw [List.pairwise_map]
      exact List.Pairwise.imp (fun h e => h (congrArg Prod.snd e)) F.nodup
    · refine List.Pairwise.imp ?_ E.nodup
      intro a1 a2 hne x hx y hy e
      obtain ⟨b1, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨b2, _, rfl⟩ := List.mem_map.mp hy
      exact hne (congrArg Prod.fst e)
  mem := by
    intro ⟨a, b⟩
    exact List.mem_flatMap.mpr ⟨a, E.mem a, List.mem_map.mpr ⟨b, F.mem b, rfl⟩⟩

/-! ### A minimum exists -/

theorem exists_max (p : Nat → Prop) :
    ∀ b, (∀ k, p k → k ≤ b) → (∃ k, p k) → ∃ k, p k ∧ ∀ j, p j → j ≤ k := by
  intro b
  induction b with
  | zero =>
    intro hb ⟨k, hk⟩
    exact ⟨k, hk, fun j hj => by have := hb j hj; have := hb k hk; omega⟩
  | succ b ih =>
    intro hb hex
    by_cases hp : p (b + 1)
    · exact ⟨b + 1, hp, hb⟩
    · refine ih ?_ hex
      intro k hk
      have h1 := hb k hk
      have h2 : k ≠ b + 1 := fun e => hp (e ▸ hk)
      omega

theorem exists_min (p : Nat → Prop) (h : ∃ k, p k) : ∃ k, p k ∧ ∀ j, p j → k ≤ j := by
  have key : ∀ b, (∃ k, k ≤ b ∧ p k) → ∃ k, p k ∧ ∀ j, p j → k ≤ j := by
    intro b
    induction b with
    | zero =>
      intro ⟨k, hk0, hk⟩
      have : k = 0 := by omega
      subst this
      exact ⟨0, hk, fun j _ => Nat.zero_le j⟩
    | succ b ih =>
      intro ⟨k, hkb, hk⟩
      by_cases hex : ∃ k, k ≤ b ∧ p k
      · exact ih hex
      · have hk1 : k = b + 1 := by
          apply Classical.byContradiction
          intro hne
          exact hex ⟨k, by omega, hk⟩
        subst hk1
        refine ⟨b + 1, hk, ?_⟩
        intro j hj
        apply Classical.byContradiction
        intro hlt
        exact hex ⟨j, by omega, hj⟩
  obtain ⟨k, hk⟩ := h
  exact key k ⟨k, Nat.le_refl k, hk⟩

variable {V : Type} {adj : V → V → Prop}

/-- **A size-first minimum exists**: among all partitions take `|Pb|` maximum, and among those
the number of edges inside parts minimum. -/
theorem exists_isMin (EV : Enum V) (EE : Enum (V × V)) (p0 : Part adj) :
    ∃ p : Part adj, p.IsMin := by
  obtain ⟨k, ⟨p1, hp1⟩, hk⟩ := exists_max (fun k => ∃ p : Part adj, EV.cnt p.Pb = k)
    EV.all.length
    (by
      intro k ⟨p, hp⟩
      rw [← hp]
      exact List.length_filter_le _ _)
    ⟨_, p0, rfl⟩
  obtain ⟨m, ⟨p, hpk, hpm⟩, hm⟩ := exists_min
    (fun m => ∃ p : Part adj, EV.cnt p.Pb = k ∧ EE.cnt p.In = m) ⟨_, p1, hp1, rfl⟩
  refine ⟨p, fun q => ⟨?_, ?_⟩⟩
  · apply EV.emb_of_cnt_le
    rw [hpk]
    exact hk _ ⟨q, rfl⟩
  · intro he
    have h1 := EV.cnt_le_of_emb _ _ he
    have h2 := hk _ ⟨q, rfl⟩
    have hq : EV.cnt q.Pb = k := by omega
    apply EE.emb_of_cnt_le
    rw [hpm]
    exact hm _ ⟨q, hq, rfl⟩

/-! ### The first partition, and gluing colourings -/

/-- An 8-colouring of the graph without the edges at `v` is a (3,3,2) partition with `v` left
out: colours 0, 1, 2; colours 3, 4, 5; colours 6, 7. -/
def partOfColouring {n : Nat} (G : Graph n) (v : Fin n) (c : Fin n → Fin 8)
    (hc : ∀ x y, G.adj x y → x ≠ v → y ≠ v → c x ≠ c y) : Part G.adj where
  u := v
  P0 := fun z => z ≠ v ∧ (c z).val < 3
  P1 := fun z => z ≠ v ∧ 3 ≤ (c z).val ∧ (c z).val < 6
  Pb := fun z => z ≠ v ∧ 6 ≤ (c z).val
  cover := by
    intro z
    by_cases h : z = v
    · exact Or.inl h
    · by_cases h3 : (c z).val < 3
      · exact Or.inr (Or.inl ⟨h, h3⟩)
      · by_cases h6 : (c z).val < 6
        · exact Or.inr (Or.inr (Or.inl ⟨h, by omega, h6⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h, by omega⟩))
  u0 := fun h => h.1 rfl
  u1 := fun h => h.1 rfl
  ub := fun h => h.1 rfl
  d01 := fun z h0 h1 => by
    have := h0.2
    have := h1.2.1
    omega
  d0b := fun z h0 hb => by
    have := h0.2
    have := hb.2
    omega
  d1b := fun z h1 hb => by
    have := h1.2.2
    have := hb.2
    omega
  col0 := ⟨fun z => ⟨(c z).val % 3, Nat.mod_lt _ (by decide)⟩, by
    intro x y hx hy hxy e
    have e' : (c x).val % 3 = (c y).val % 3 := congrArg Fin.val e
    have := hx.2
    have := hy.2
    exact hc x y hxy hx.1 hy.1 (Fin.ext (by omega))⟩
  col1 := ⟨fun z => ⟨(c z).val % 3, Nat.mod_lt _ (by decide)⟩, by
    intro x y hx hy hxy e
    have e' : (c x).val % 3 = (c y).val % 3 := congrArg Fin.val e
    have := hx.2.1
    have := hx.2.2
    have := hy.2.1
    have := hy.2.2
    exact hc x y hxy hx.1 hy.1 (Fin.ext (by omega))⟩
  colb := ⟨fun z => ⟨(c z).val % 2, Nat.mod_lt _ (by decide)⟩, by
    intro x y hx hy hxy e
    have e' : (c x).val % 2 = (c y).val % 2 := congrArg Fin.val e
    have := hx.2
    have := hy.2
    have := (c x).isLt
    have := (c y).isLt
    exact hc x y hxy hx.1 hy.1 (Fin.ext (by omega))⟩

/-- The colour of `z` when three colourings are put side by side. -/
noncomputable def glueVal {W : Type} (A0 A1 : W → Prop) (c0 c1 : W → Fin 3) (cb : W → Fin 2)
    (z : W) : Nat :=
  if A0 z then (c0 z).val else if A1 z then 3 + (c1 z).val else 6 + (cb z).val

theorem glueVal_cases {W : Type} (A0 A1 Ab : W → Prop) (c0 c1 : W → Fin 3) (cb : W → Fin 2)
    (z : W) (hcov : A0 z ∨ A1 z ∨ Ab z) :
    (A0 z ∧ glueVal A0 A1 c0 c1 cb z = (c0 z).val) ∨
    (A1 z ∧ glueVal A0 A1 c0 c1 cb z = 3 + (c1 z).val) ∨
    (Ab z ∧ glueVal A0 A1 c0 c1 cb z = 6 + (cb z).val) := by
  unfold glueVal
  by_cases h0 : A0 z
  · rw [if_pos h0]
    exact Or.inl ⟨h0, rfl⟩
  · rw [if_neg h0]
    by_cases h1 : A1 z
    · rw [if_pos h1]
      exact Or.inr (Or.inl ⟨h1, rfl⟩)
    · rw [if_neg h1]
      rcases hcov with h | h | h
      · exact absurd h h0
      · exact absurd h h1
      · exact Or.inr (Or.inr ⟨h, rfl⟩)

/-- Three properly coloured sets, with 3, 3 and 2 colours, that cover the graph give an
8-colouring. -/
theorem glue8 {n : Nat} (G : Graph n) (A0 A1 Ab : Fin n → Prop) (hcov : ∀ z, A0 z ∨ A1 z ∨ Ab z)
    (h0 : ∃ c : Fin n → Fin 3, ProperOn G.adj A0 c)
    (h1 : ∃ c : Fin n → Fin 3, ProperOn G.adj A1 c)
    (hb : ∃ c : Fin n → Fin 2, ProperOn G.adj Ab c) : G.Colourable 8 := by
  obtain ⟨c0, hc0⟩ := h0
  obtain ⟨c1, hc1⟩ := h1
  obtain ⟨cb, hcb⟩ := hb
  have hlt : ∀ z, glueVal A0 A1 c0 c1 cb z < 8 := by
    intro z
    have := (c0 z).isLt
    have := (c1 z).isLt
    have := (cb z).isLt
    rcases glueVal_cases A0 A1 Ab c0 c1 cb z (hcov z) with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> omega
  refine ⟨fun z => ⟨glueVal A0 A1 c0 c1 cb z, hlt z⟩, ?_⟩
  intro x y hxy e
  have e' : glueVal A0 A1 c0 c1 cb x = glueVal A0 A1 c0 c1 cb y := congrArg Fin.val e
  have := (c0 x).isLt
  have := (c1 x).isLt
  have := (cb x).isLt
  have := (c0 y).isLt
  have := (c1 y).isLt
  have := (cb y).isLt
  rcases glueVal_cases A0 A1 Ab c0 c1 cb x (hcov x) with ⟨hx, ex⟩ | ⟨hx, ex⟩ | ⟨hx, ex⟩ <;>
    rcases glueVal_cases A0 A1 Ab c0 c1 cb y (hcov y) with ⟨hy, ey⟩ | ⟨hy, ey⟩ | ⟨hy, ey⟩ <;>
    first
      | exact hc0 x y hx hy hxy (Fin.ext (by omega))
      | exact hc1 x y hx hy hxy (Fin.ext (by omega))
      | exact hcb x y hx hy hxy (Fin.ext (by omega))
      | omega

/-! ### The left-out vertex fits a 3-part -/

theorem filter3_length {α : Type} (A B C : α → Prop) (hAB : ∀ a, A a → ¬ B a)
    (hAC : ∀ a, A a → ¬ C a) (hBC : ∀ a, B a → ¬ C a) :
    ∀ l : List α, (l.filter (fun a => decide (A a))).length +
      (l.filter (fun a => decide (B a))).length +
      (l.filter (fun a => decide (C a))).length ≤ l.length
  | [] => by simp
  | a :: l => by
    have ih := filter3_length A B C hAB hAC hBC l
    by_cases hA : A a
    · have hB := hAB a hA
      have hC := hAC a hA
      simp only [List.filter_cons, decide_eq_true hA, decide_eq_false hB, decide_eq_false hC,
        if_true, List.length_cons]
      simp only [Bool.false_eq_true, if_false]
      omega
    · by_cases hB : B a
      · have hC := hBC a hB
        simp only [List.filter_cons, decide_eq_false hA, decide_eq_true hB, decide_eq_false hC,
          if_true, List.length_cons]
        simp only [Bool.false_eq_true, if_false]
        omega
      · by_cases hC : C a
        · simp only [List.filter_cons, decide_eq_false hA, decide_eq_false hB, decide_eq_true hC,
            if_true, List.length_cons]
          simp only [Bool.false_eq_true, if_false]
          omega
        · simp only [List.filter_cons, decide_eq_false hA, decide_eq_false hB, decide_eq_false hC,
            List.length_cons]
          simp only [Bool.false_eq_true, if_false]
          omega

theorem list_le3 {α : Type} (d : α) : ∀ l : List α, l.length ≤ 3 →
    ∃ z1 z2 z3, ∀ z, z ∈ l → z = z1 ∨ z = z2 ∨ z = z3
  | [], _ => ⟨d, d, d, fun z h => absurd h (by simp)⟩
  | [a], _ => ⟨a, a, a, fun z h => Or.inl (by simpa using h)⟩
  | [a, b], _ => ⟨a, b, b, fun z h => by
      rcases List.mem_cons.mp h with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl (by simpa using e))⟩
  | [a, b, c], _ => ⟨a, b, c, fun z h => by
      rcases List.mem_cons.mp h with e | e
      · exact Or.inl e
      · rcases List.mem_cons.mp e with e | e
        · exact Or.inr (Or.inl e)
        · exact Or.inr (Or.inr (by simpa using e))⟩
  | _ :: _ :: _ :: _ :: _, h => absurd h (by simp only [List.length_cons]; omega)

theorem list_le2 {α : Type} (d : α) : ∀ l : List α, l.length ≤ 2 →
    ∃ z1 z2, ∀ z, z ∈ l → z = z1 ∨ z = z2
  | [], _ => ⟨d, d, fun z h => absurd h (by simp)⟩
  | [a], _ => ⟨a, a, fun z h => Or.inl (by simpa using h)⟩
  | [a, b], _ => ⟨a, b, fun z h => by
      rcases List.mem_cons.mp h with e | e
      · exact Or.inl e
      · exact Or.inr (by simpa using e)⟩
  | _ :: _ :: _ :: _, h => absurd h (by simp only [List.length_cons]; omega)

theorem list_le1 {α : Type} (d : α) : ∀ l : List α, l.length ≤ 1 →
    ∃ z1, ∀ z, z ∈ l → z = z1
  | [], _ => ⟨d, fun z h => absurd h (by simp)⟩
  | [a], _ => ⟨a, fun z h => by simpa using h⟩
  | _ :: _ :: _, h => absurd h (by simp only [List.length_cons]; omega)

/-- **The left-out vertex fits a 3-part.**  In a graph with maximum degree at most 9 that has no
8-colouring, the left-out vertex of a (3,3,2) partition has at most three neighbours in `P0` or
at most three in `P1`. -/
theorem start_fits {n : Nat} {G : Graph n} (hd : G.MaxDegLE 9) (hnc : ¬ G.Colourable 8)
    (p : Part G.adj) :
    (∃ z1 z2 z3, ∀ z, p.P0 z → G.adj p.u z → z = z1 ∨ z = z2 ∨ z = z3) ∨
    (∃ z1 z2 z3, ∀ z, p.P1 z → G.adj p.u z → z = z1 ∨ z = z2 ∨ z = z3) := by
  obtain ⟨l, hl, hmem⟩ := hd p.u
  have hsum := filter3_length p.P0 p.P1 p.Pb p.d01 p.d0b p.d1b l
  have m0 : ∀ z, p.P0 z → G.adj p.u z → z ∈ l.filter (fun a => decide (p.P0 a)) :=
    fun z hz ha => List.mem_filter.mpr ⟨hmem z ha, decide_eq_true hz⟩
  have m1 : ∀ z, p.P1 z → G.adj p.u z → z ∈ l.filter (fun a => decide (p.P1 a)) :=
    fun z hz ha => List.mem_filter.mpr ⟨hmem z ha, decide_eq_true hz⟩
  have mb : ∀ z, p.Pb z → G.adj p.u z → z ∈ l.filter (fun a => decide (p.Pb a)) :=
    fun z hz ha => List.mem_filter.mpr ⟨hmem z ha, decide_eq_true hz⟩
  -- at least three neighbours in P0
  have g0 : ¬ (l.filter (fun a => decide (p.P0 a))).length ≤ 2 := by
    intro h
    obtain ⟨a1, a2, ha⟩ := list_le2 p.u _ h
    obtain ⟨c0, hc0⟩ := p.col0
    have hext := extend_le_two G.adj G.symm G.irrefl p.P0 c0 hc0 p.u a1 a2 p.u0
      (fun z hz hz' => ha z (m0 z hz hz')) (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)
    apply hnc
    refine glue8 G (fun z => p.P0 z ∨ z = p.u) p.P1 p.Pb ?_ hext p.col1 p.colb
    intro z
    rcases p.cover z with h | h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have g1 : ¬ (l.filter (fun a => decide (p.P1 a))).length ≤ 2 := by
    intro h
    obtain ⟨a1, a2, ha⟩ := list_le2 p.u _ h
    obtain ⟨c1, hc1⟩ := p.col1
    have hext := extend_le_two G.adj G.symm G.irrefl p.P1 c1 hc1 p.u a1 a2 p.u1
      (fun z hz hz' => ha z (m1 z hz hz')) (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)
    apply hnc
    refine glue8 G p.P0 (fun z => p.P1 z ∨ z = p.u) p.Pb ?_ p.col0 hext p.colb
    intro z
    rcases p.cover z with h | h | h | h
    · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inl h
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inr h)
  have gb : ¬ (l.filter (fun a => decide (p.Pb a))).length ≤ 1 := by
    intro h
    obtain ⟨a1, ha⟩ := list_le1 p.u _ h
    obtain ⟨cb, hcb⟩ := p.colb
    have hext := extend_le_one G.adj G.symm G.irrefl p.Pb cb hcb p.u a1
      (fun z hz hz' => ha z (mb z hz hz')) (0 : Fin 2) 1 (by decide)
    apply hnc
    refine glue8 G p.P0 p.P1 (fun z => p.Pb z ∨ z = p.u) ?_ p.col0 p.col1 hext
    intro z
    rcases p.cover z with h | h | h | h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  by_cases h0 : (l.filter (fun a => decide (p.P0 a))).length ≤ 3
  · obtain ⟨z1, z2, z3, hz⟩ := list_le3 p.u _ h0
    exact Or.inl ⟨z1, z2, z3, fun z hz0 ha => hz z (m0 z hz0 ha)⟩
  · have h1 : (l.filter (fun a => decide (p.P1 a))).length ≤ 3 := by omega
    obtain ⟨z1, z2, z3, hz⟩ := list_le3 p.u _ h1
    exact Or.inr ⟨z1, z2, z3, fun z hz1 ha => hz z (m1 z hz1 ha)⟩

/-! ### Positions -/

/-- Where each vertex is: the left-out vertex in the part `q`, the others in their parts. -/
noncomputable def locOf (p : Part adj) (q : Fin 3) (z : V) : Fin 3 :=
  if z = p.u then q else if p.P0 z then 0 else if p.P1 z then 1 else 2

theorem locOf_u (p : Part adj) (q : Fin 3) : locOf p q p.u = q := by
  unfold locOf
  rw [if_pos rfl]

theorem locOf_eq0 (p : Part adj) (q : Fin 3) (z : V) (hz : z ≠ p.u) :
    locOf p q z = 0 ↔ p.P0 z := by
  unfold locOf
  rw [if_neg hz]
  by_cases h0 : p.P0 z
  · rw [if_pos h0]
    exact ⟨fun _ => h0, fun _ => rfl⟩
  · rw [if_neg h0]
    by_cases h1 : p.P1 z
    · rw [if_pos h1]
      exact ⟨fun e => absurd e (by decide), fun h => absurd h h0⟩
    · rw [if_neg h1]
      exact ⟨fun e => absurd e (by decide), fun h => absurd h h0⟩

theorem locOf_eq1 (p : Part adj) (q : Fin 3) (z : V) (hz : z ≠ p.u) :
    locOf p q z = 1 ↔ p.P1 z := by
  unfold locOf
  rw [if_neg hz]
  by_cases h0 : p.P0 z
  · rw [if_pos h0]
    exact ⟨fun e => absurd e (by decide), fun h => absurd h (p.d01 z h0)⟩
  · rw [if_neg h0]
    by_cases h1 : p.P1 z
    · rw [if_pos h1]
      exact ⟨fun _ => h1, fun _ => rfl⟩
    · rw [if_neg h1]
      exact ⟨fun e => absurd e (by decide), fun h => absurd h h1⟩

theorem locOf_eq2 (p : Part adj) (q : Fin 3) (z : V) (hz : z ≠ p.u) :
    locOf p q z = 2 ↔ p.Pb z := by
  unfold locOf
  rw [if_neg hz]
  by_cases h0 : p.P0 z
  · rw [if_pos h0]
    exact ⟨fun e => absurd e (by decide), fun h => absurd h (p.d0b z h0)⟩
  · rw [if_neg h0]
    by_cases h1 : p.P1 z
    · rw [if_pos h1]
      exact ⟨fun e => absurd e (by decide), fun h => absurd h (p.d1b z h1)⟩
    · rw [if_neg h1]
      refine ⟨fun _ => ?_, fun _ => rfl⟩
      rcases p.cover z with h | h | h | h
      · exact absurd h hz
      · exact absurd h h0
      · exact absurd h h1
      · exact h

end BK
