import CloseLayer

/-! Bottom-up preparation. Keep the original hole, recolor one occupied
row at a time, and fill the hole last. Port permutations may be chosen
anew at every position. -/
namespace Reopen
open Finset Function
open scoped Classical
variable {W U V F Q : Type}

def Live (B : Net W Q) (x : W) (h : W → C) :=
  ∃ p : Witness Q, (∀ q, Injective (p q)) ∧
    ∀ q s, B q s ≠ x → h (B q s) ≠ p q s.1

/-- A stored color at x is ignored until the final placement. -/
inductive Run (P : (W → C) → Prop) : (W → C) → (W → C) → Prop
  | stay {f} (ok : P f) : Run P f f
  | next {f g h} (path : Run P f g) (ok : P h)
      (v : W) (away : ∀ w, w ≠ v → g w = h w) : Run P f h

variable {P : (W → C) → Prop} {f g h : W → C}

theorem Run.join (p : Run P f g) (r : Run P g h) : Run P f h := by
  induction r with
  | stay => exact p
  | next _ ok v away ih => exact .next ih ok v away

theorem Run.lift {R : (U → C) → Prop} (p : Run P f g)
    (T : (W → C) → (U → C)) (place : W → U)
    (valid : ∀ y, P y → R (T y))
    (locality : ∀ a b v, (∀ w, w ≠ v → a w = b w) → ∀ u, u ≠ place v → T a u = T b u) :
    Run R (T f) (T g) := by
  induction p with
  | stay ok => exact .stay (valid _ ok)
  | next _ ok v away ih => exact .next ih (valid _ ok) (place v) (locality _ _ _ away)

theorem box [Fintype W] (ok : ∀ y, (∀ w, y w = f w ∨ y w = g w) → P y) :
    Run P f g := by
  let mix := fun (A : Finset W) w => if w ∈ A then g w else f w
  have go (A : Finset W) : Run P f (mix A) := by
    induction A using Finset.induction_on with
    | empty =>
      rw [show mix ∅ = f by ext; simp [mix]]
      exact .stay (ok _ (fun _ => .inl rfl))
    | @insert v A _ ih =>
      refine .next ih (ok _ ?_) v ?_
      · intro w
        unfold mix; split <;> simp
      intro w ne
      simp [mix,ne]
  simpa [mix] using go univ

def OneBlank (B : Net W Q) (x : W) (f : W → C) :=
  ∃ h p, Run (Live B x) f h ∧ Good B h p

variable [Fintype V] [Fintype F] [Fintype Q] {n : ℕ}

/-- On the boundary we must also respect one prescribed exclusion
per pair, both on the way and in the final solution. -/
def Ready (S : Seed V F Q n) :=
  ∀ (b : Bool) (z : F → C), (∀ i, S.l i ≠ z i) →
    ∃ h p, Run (fun y => Live S.net (S.net S.root (0,b)) y ∧
      ∀ i j, y (.inr (i,j)) ≠ z i) (extend S.f S.l b) h ∧
      Good S.net h p ∧ ∀ i j, h (.inr (i,j)) ≠ z i

/-- Make room in the first ordinary port before changing the parent
pair. d is the old color at the three ordinary pairs. e is the one
color excluded at the parent. -/
def spare (a b c : C) : C :=
  if 0 ≠ a ∧ 0 ≠ b ∧ 0 ≠ c then 0 else if 1 ≠ a ∧ 1 ≠ b ∧ 1 ≠ c then 1
  else if 2 ≠ a ∧ 2 ≠ b ∧ 2 ≠ c then 2 else 3

theorem spare_ok : ∀ a b c, spare a b c ≠ a ∧ spare a b c ≠ b ∧ spare a b c ≠ c :=
  by decide

def after (d e : C) : C → C :=
  if d = e then rot d else (Equiv.swap d (rot e 1)) ∘ rot e

def prepare (d e z : C) (k : T) : C :=
  if d ≠ e ∧ k = 0 then spare d z (rot d 1) else d

theorem prep_ok : ∀ d e z k, d ≠ z →
    prepare d e z k ≠ z ∧ prepare d e z k ≠ rot d (port k) ∧
      prepare d e z k ≠ after d e (port k) := by decide

theorem gate_color : ∀ d e, after d e 0 = e ∧ Injective (after d e) := by
  unfold Injective; decide

def bottom (c : C) : Rows Bool Leaf → C :=
  Sum.elim (fun _ => 1) (fun z => if z.1 = (1,1) then c else oldLeaf z.1)

def early (b : Bool) (c : C) : Witness C :=
  let u : C := if c = 2 then 2 else 3
  let w : C := if c = 2 then 3 else 2
  ![![0,1,2,3],if b then ![u,1,w,0] else ![1,u,w,0],![2,0,1,3],![3,0,1,2]]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
theorem baseReady : Ready firstSeed := by
  have earlyOk : ∀ b c, (∀ q, Injective (early b c q)) ∧
      ∀ q s, base q s ≠ base 0 (0,b) →
        extend start oldLeaf b (base q s) ≠ early b c q s.1 ∧
        bottom c (base q s) ≠ early b c q s.1 := by unfold Injective; decide
  have finalOk : ∀ c, c ≠ 1 → Good base (bottom c) answer := by
    unfold Good Injective; decide
  intro b z freshZ
  change ∀ i, oldLeaf i ≠ z i at freshZ
  let c := gap 1 (z (1,1))
  have fin (i) (j) : bottom c (.inr (i,j)) ≠ z i := by
    by_cases e : i = (1,1)
    · subst i; exact Ne.symm (gap_ok 1 _).2
    simpa [bottom,e] using freshZ i
  refine ⟨bottom c,answer,box ?_,finalOk _ (Ne.symm (gap_ok _ _).1),fin⟩
  intro y hy
  constructor
  · refine ⟨early b c,(earlyOk b c).1,?_⟩
    intro q s ne
    have d := (earlyOk b c).2 q s ne
    rcases hy (base q s) with e|e
    · exact e.symm ▸ d.1
    exact e.symm ▸ d.2
  intro i j
  rcases hy (.inr (i,j)) with e|e
  · rw [e]; exact freshZ i
  rw [e]; exact fin i j

theorem growReady {S : Seed V F Q n} (ready : Ready S) : Ready (growSeed S) := by
  intro b z hz
  let x := S.net S.root (0,b)
  let e := fun i => other (S.l i) 0
  let d := fun i t => other (S.l i) t
  let K := fun i t k => prepare (d i t) (e i) (z (i,t,k)) k
  have diff (i t k) : d i t ≠ z (i,t,k) := hz (i,t,k)
  have spec (i t k) := prep_ok (d i t) (e i) _ k (diff i t k)
  let up := fun y : Rows V F → C =>
    Sum.elim y (fun w : Next F × Bool => K w.1.1 w.1.2.1 w.1.2.2)
  let finish := fun p : Witness Q =>
    Sum.elim p (fun w : F × T => after (d w.1 w.2) (e w.1))
  have capped (y : Rows V F → C) (i : Next F) (j) : up y (.inr (i,j)) ≠ z i :=
    (spec _ _ _).1
  have inj (p : Witness Q) (ok : ∀ q, Injective (p q)) :
      ∀ q, Injective (finish p q) := by
    rintro (q|⟨i,t⟩)
    · exact ok q
    exact (gate_color _ _).2
  have gates (y : Rows V F → C) (m : ∀ i j, y (.inr (i,j)) ≠ e i)
      (p : Witness Q) (i : F) (t : T) (s : Slot) :
      up y (gate i t s) ≠ finish p (.inr (i,t)) s.1 := by
    obtain ⟨c,j⟩ := s
    rcases casesPort c with rfl|⟨k,rfl⟩
    · change y (.inr (i,j)) ≠ after (d i t) (e i) 0
      rw [(gate_color _ _).1]; exact m i j
    exact (spec i t k).2.2
  obtain ⟨h,p,path,ok,avoid⟩ := ready b e (fun i => Ne.symm (fresh _ _))
  refine ⟨up h,finish p,?_,⟨inj _ ok.1,?_⟩,capped h⟩
  · let P := fun y => Live (grow S.net) (.inl x) y ∧ ∀ i j, y (.inr (i,j)) ≠ z i
    have first : Run P (extend (extend S.f S.l) (child S.l) b) (up (extend S.f S.l b)) := by
      apply box
      intro y hy
      have old (v) : y (.inl v) = extend S.f S.l b v := (hy (.inl v)).elim id id
      constructor
      · refine ⟨(growSeed S).p b,(growSeed S).near.1 b,?_⟩
        rintro (q|⟨i,t⟩) s ne
        · change y (.inl (S.net q s)) ≠ S.p b q s.1
          rw [old]
          intro hit
          obtain ⟨rfl,rfl⟩ := (S.near.2.2.1 b q s).mp hit
          exact ne rfl
        obtain ⟨c,j⟩ := s
        rcases casesPort c with rfl|⟨k,rfl⟩
        · change y (.inl (.inr (i,j))) ≠ rot (d i t) 0
          rw [old]
          rw [show rot (d i t) 0 = d i t from (show ∀ c, rot c 0 = c by decide) _]
          exact Ne.symm (fresh (S.l i) t)
        change y (.inr ((i,t,k),j)) ≠ rot (d i t) (port k)
        rcases hy (.inr ((i,t,k),j)) with eq|eq
        · rw [eq]; exact Ne.symm (fresh (d i t) k)
        rw [eq]; exact (spec i t k).2.1
      intro i j
      rcases hy (.inr (i,j)) with eq|eq
      · rw [eq]; exact hz i
      rw [eq]; exact capped _ _ _
    apply first.join
    apply path.lift up Sum.inl
    · rintro y ⟨⟨ρ,a,m⟩,l⟩
      refine ⟨⟨finish ρ,inj _ a,?_⟩,capped y⟩
      rintro (q|⟨i,t⟩) s ne
      · exact m q s (fun t => ne (congrArg Sum.inl t))
      exact gates y l ρ i t s
    rintro y w v away (u|u) ne
    · exact away u (fun t => ne (congrArg Sum.inl t))
    rfl
  rintro (q|⟨i,t⟩) s
  · exact ok.2 q s
  exact gates h avoid p i t s

theorem closeReady {S : Seed V F Q n} (ready : Ready S) (b : Bool) :
    OneBlank (close S.net) (close S.net (.inl (0,S.root)) (0,b)) (extended S b) := by
  let z := fun i => gap (S.l i) (S.g (.inr (i,false)))
  obtain ⟨h,p,path,ok,avoid⟩ := ready b z (fun _ => (gap_ok _ _).1)
  have safe (y : Rows V F → C) (l : ∀ i j, y (.inr (i,j)) ≠ z i)
      (π : Witness Q) (q : Extra Q F) (s : Slot)
      (eq : painted S y (close S.net q s) = paint S π q s.1) :
      ∃ j, q = .inl (0,j) ∧ y (S.net j s) = π j s.1 := by
    rcases q with ⟨c,j⟩|⟨i,t⟩
    · by_cases e : c = 0
      · subst c; exact ⟨j,rfl,eq⟩
      simp [painted,paint,close,e,(rotInj c).eq_iff,S.ok.2 j s] at eq
    by_cases e : s.1 = 0
    · have id0 : ∀ a, rot 0 a = a := by decide
      simp [painted,close,paint,e,id0] at eq
      exact (l i s.2 eq).elim
    simp [painted,paint,close,e,(rotInj s.1).eq_iff,S.equal i s.2,(gap_ok (S.l i)
      (S.g (.inr (i,false)))).2] at eq
  refine ⟨painted S h,paint S p,?_,paintInj S ok.1,?_⟩
  · apply path.lift (painted S) (fun w => (0,w))
    · rintro y ⟨⟨π,d,m⟩,l⟩
      refine ⟨paint S π,paintInj S d,?_⟩
      intro q s ne eq
      obtain ⟨j,rfl,t⟩ := safe y l π q s eq
      exact m j s (fun a => ne (congrArg (fun w => (0,w)) a)) t
    rintro y w v away ⟨c,u⟩ ne
    by_cases e : c = 0
    · subst c
      exact away u (fun a => ne (congrArg (fun w => (0,w)) a))
    simp [painted,e]
  intro q s eq
  obtain ⟨j,_,t⟩ := safe h avoid p q s eq
  exact ok.2 j s t

def Prepared (m : ℕ) : Prop :=
  ∃ (V F Q : Type) (_ : Fintype V) (_ : Fintype F) (_ : Fintype Q)
    (S : Seed V F Q m), Ready S

theorem prepared (k : ℕ) : Prepared (2*k) := by
  induction k with
  | zero => exact ⟨Bool,Leaf,C,inferInstance,inferInstance,inferInstance,firstSeed,baseReady⟩
  | succ k ih =>
    obtain ⟨V,F,Q,d,e,h,S,r⟩ := ih
    rw [Nat.mul_succ]
    exact ⟨Rows V F,Next F,More Q F,inferInstance,inferInstance,inferInstance,growSeed S,
      growReady r⟩

/-- Arbitrarily many compulsory changes with just the original blank. -/
theorem deepNarrow (k : ℕ) :
    ∃ (W Q : Type) (_ : Fintype W) (_ : Fintype Q)
      (B : Net W Q) (root : Q) (f : Bool → W → C) (p : Bool → Witness Q),
      Simple B ∧ (∀ w, deg B w = 4) ∧ Repairs B root f p ∧
      (∀ b, OneBlank B (B root (0,b)) (f b)) ∧
      ∀ g ρ, Good B g ρ → 2*k + 2 ≤ loss f g := by
  obtain ⟨V,F,Q,d,e,h,S,r⟩ := prepared k
  exact ⟨Copies V F,Extra Q F,inferInstance,inferInstance,close S.net,.inl (0,S.root),
    extended S,fun b => paint S (S.p b),simpleClose S.simple,degreeClose S,nearClose S,
    closeReady r,costClose S⟩

end Reopen
