import Layer

/-! Four copies fill every unused contact. Only the first copy carries
the two defects. All other copies carry a common full coloring. -/
namespace Reopen
open Finset Function
open scoped Classical

variable {V F Q : Type}
abbrev Copies (V F : Type) := C × Rows V F
abbrev Extra (Q F : Type) := (C × Q) ⊕ (F × T)

def close (B : Net (Rows V F) Q) : Net (Copies V F) (Extra Q F)
  | .inl (c,q), s => (c, B q s)
  | .inr (i,_), s => (s.1, .inr (i,s.2))

theorem simpleClose {B : Net (Rows V F) Q} (h : Simple B) : Simple (close B) := by
  rintro (⟨c,q⟩|⟨i,t⟩) ⟨a,b⟩ ⟨d,e⟩ eq
  · exact h q (congrArg Prod.snd eq)
  simpa [close] using eq

variable [Fintype V] [Fintype F] [Fintype Q] {n : ℕ}

theorem degreeClose (S : Seed V F Q n) : ∀ w, deg (close S.net) w = 4 := by
  rintro ⟨d,v⟩
  have left (c : C) (q) : Meets (close S.net) (.inl (c,q)) (d,v) ↔
      d = c ∧ Meets S.net q v := by simp [Meets,close,eq_comm]
  have right (i : F) (t : T) : Meets (close S.net) (.inr (i,t)) (d,v) ↔
      ∃ b, v = .inr (i,b) := by simp [Meets,close,eq_comm]
  rw [deg,card_filter,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp_rw [left,right,ite_and]
  have first : ∑ c : C, ∑ q, (if d = c then if Meets S.net q v then 1 else 0 else 0) =
      deg S.net v := by
    rw [sum_comm]
    simp [deg]
  rw [first]
  cases v with
  | inl v => simp [S.inside]
  | inr z =>
    obtain ⟨j,b⟩ := z
    simp [S.outside]

def gap (x y : C) : C := if x ≠ 0 ∧ y ≠ 0 then 0 else
  if x ≠ 1 ∧ y ≠ 1 then 1 else 2

theorem gap_ok : ∀ x y, x ≠ gap x y ∧ y ≠ gap x y := by decide
theorem turnInj : ∀ a : C, Injective (fun i => rot i a) := by unfold Injective; decide

variable (S : Seed V F Q n)

def painted (w : Rows V F → C) : Copies V F → C :=
  fun z => if z.1 = 0 then w z.2 else rot z.1 (S.g z.2)

def paint (p : Witness Q) : Witness (Extra Q F)
  | .inl (c,q) => if c = 0 then p q else rot c ∘ S.r q
  | .inr (i,_) => fun k => rot k (gap (S.l i) (S.g (.inr (i,false))))

theorem paintInj {p : Witness Q} (inj : ∀ q, Injective (p q)) :
    ∀ z, Injective (paint S p z) := by
  rintro (⟨c,q⟩|⟨i,t⟩)
  · by_cases e : c = 0
    · simpa [paint,e] using inj q
    simpa [paint,e] using (rotInj c).comp (S.ok.1 q)
  exact turnInj _

theorem plain (w : Rows V F → C) (p : Witness Q)
    (outside : ∀ i b, w (.inr (i,b)) = S.l i ∨ w (.inr (i,b)) = S.g (.inr (i,false)))
    (z : Extra Q F) (s : Slot) :
    painted S w (close S.net z s) = paint S p z s.1 ↔
    ∃ q, z = .inl (0,q) ∧ w (S.net q s) = p q s.1 := by
  rcases z with ⟨c,q⟩|⟨i,t⟩
  · by_cases e : c = 0
    · simp [painted,paint,close,e]
    simp [painted,paint,close,e,(rotInj c).eq_iff,S.ok.2 q s]
  have n := gap_ok (S.l i) (S.g (.inr (i,false)))
  by_cases e : s.1 = 0
  · have id0 : ∀ a, rot 0 a = a := by decide
    simp [painted,close,paint,e,id0]
    rcases outside i s.2 with h|h
    · rw [h]; exact n.1
    rw [h]; exact n.2
  simp [painted,paint,close,e,(rotInj s.1).eq_iff,S.equal i s.2,n.2]

def extended (b : Bool) := painted S (extend S.f S.l b)

theorem nearClose : Repairs (close S.net) (.inl (0,S.root)) (extended S)
    (fun b => paint S (S.p b)) := by
  refine ⟨fun b => paintInj S (S.near.1 b),by simp [paint,S.near.2.1],?_,?_⟩
  · intro b q s
    rw [extended,plain S _ _ (fun _ _ => .inl rfl)]
    simp [S.near.2.2.1]
  rintro ⟨c,w⟩
  by_cases e : c = 0
  · simpa [extended,painted,close,e] using S.near.2.2.2 w
  simp [extended,painted,close,e]

theorem fullClose : Good (close S.net) (painted S S.g) (paint S S.r) := by
  refine ⟨paintInj S S.ok.1,?_⟩
  intro q s h
  obtain ⟨z,_,e⟩ := (plain S S.g S.r (fun i b => .inr (S.equal i b)) q s).mp h
  exact S.ok.2 z s e

theorem costClose (w : Copies V F → C) (π : Witness (Extra Q F))
    (ok : Good (close S.net) w π) : n + 2 ≤ loss (extended S) w := by
  let h := fun v => w (0,v)
  have old : Good S.net h (fun q => π (.inl (0,q))) :=
    ⟨fun q => ok.1 (.inl (0,q)),fun q s => ok.2 (.inl (0,q)) s⟩
  obtain ⟨d,i,both⟩ := S.force h _ old
  apply (lossStep S h d i both).trans
  unfold loss
  rw [card_filter,card_filter,Fintype.sum_prod_type]
  apply le_trans _ (single_le_sum _ (mem_univ (0 : C)))
  · simp [extended,painted,h]
  intro _ _; exact Nat.zero_le _

def ExistsSeed (n : ℕ) : Prop :=
  ∃ (V F Q : Type) (_ : Fintype V) (_ : Fintype F) (_ : Fintype Q),
    Nonempty (Seed V F Q n)

theorem layers (k : ℕ) : ExistsSeed (2*k) := by
  induction k with
  | zero => exact ⟨Bool,Leaf,C,inferInstance,inferInstance,inferInstance,seed⟩
  | succ k ih =>
    obtain ⟨V,F,Q,d,e,h,⟨T⟩⟩ := ih
    rw [Nat.mul_succ]
    exact ⟨Rows V F,Next F,More Q F,inferInstance,inferInstance,inferInstance,layer T⟩

/-- For every k there is a colorable, fully occupied instance with
two repairs differing on just the two low ends of a port. Every
solution changes at least 2k+2 of their old agreements, even if
the distinguished clique also gets a new permutation. -/
theorem unbounded (k : ℕ) :
    ∃ (W Q : Type) (_ : Fintype W) (_ : Fintype Q)
      (B : Net W Q) (root : Q) (f : Bool → W → C) (p : Bool → Witness Q),
      Simple B ∧ (∀ w, deg B w = 4) ∧ Repairs B root f p ∧
      (∃ h π, Good B h π) ∧
      ∀ g ρ, Good B g ρ → 2*k + 2 ≤ loss f g := by
  obtain ⟨V,F,Q,d,e,h,⟨G⟩⟩ := layers k
  exact ⟨Copies V F,Extra Q F,inferInstance,inferInstance,close G.net,.inl (0,G.root),
    extended G,fun b => paint G (G.p b),simpleClose G.simple,degreeClose G,nearClose G,
    ⟨_,_,fullClose G⟩,costClose G⟩

/-- Align the root colors in two new partial repairs. If a former
disagreement now agrees, one side already solves the whole instance. -/
theorem merge {W I : Type} {B : Net W I} {root : I} {f : Bool → W → C}
    {p : Bool → Witness I} (start : Repairs B root f p)
    (g : Bool → W → C) (π : Bool → Witness I)
    (inj : ∀ b q, Injective (π b q)) (aligned : π false root = π true root)
    (legal : ∀ b q s, g b (B q s) = π b q s.1 → q = root ∧ s = (0,b))
    {w} (diff : f false w ≠ f true w) (same : g false w = g true w) :
    ∃ b, Good B (g b) (π b) := by
  obtain ⟨b,rfl⟩ := (start.2.2.2 w).mp diff
  refine ⟨b,inj b,?_⟩
  intro q s h
  obtain ⟨rfl,rfl⟩ := legal b q s h
  cases b with
  | false =>
    rw [same,aligned] at h
    exact Bool.false_ne_true (congrArg Prod.snd (legal true q _ h).2)
  | true =>
    rw [← same,← aligned] at h
    exact Bool.false_ne_true (congrArg Prod.snd (legal false q _ h).2).symm

end Reopen
