import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-! A family requiring arbitrarily many old agreements to be reopened.
Each clique has four ports, each with two low rows. -/
namespace Reopen
open Finset Function
open scoped Classical
abbrev C := Fin 4
abbrev T := Fin 3
abbrev Slot := C × Bool
abbrev Net (W Q : Type) := Q → Slot → W
abbrev Witness (Q : Type) := Q → C → C

variable {V F Q W : Type}

def Simple (B : Net W Q) := ∀ q, Injective (B q)
def Meets (B : Net W Q) (q : Q) (w : W) := ∃ s, B q s = w
noncomputable def deg [Fintype Q] (B : Net W Q) (w : W) :=
  #(univ.filter fun q => Meets B q w)
def Good (B : Net W Q) (g : W → C) (p : Witness Q) :=
  (∀ q, Injective (p q)) ∧ ∀ q s, g (B q s) ≠ p q s.1

/-- Two deletions at one port. In repair b the unique conflict
is at the slot b of port 0 of the distinguished clique. -/
def Repairs (B : Net W Q) (root : Q) (f : Bool → W → C) (p : Bool → Witness Q) :=
  (∀ b q, Injective (p b q)) ∧ p false root = p true root ∧
  (∀ b q s, f b (B q s) = p b q s.1 ↔ q = root ∧ s = (0,b)) ∧
  ∀ w, f false w ≠ f true w ↔ ∃ b, w = B root (0,b)

noncomputable def loss [Fintype W] (f : Bool → W → C) (g : W → C) :=
  #(univ.filter fun w => f false w = f true w ∧ g w ≠ f false w)

abbrev Rows (V F : Type) := V ⊕ (F × Bool)

def extend (f : Bool → V → C) (l : F → C) (b : Bool) : Rows V F → C :=
  Sum.elim (f b) fun z => l z.1

/-- Internal lows have degree four. Each boundary pair has degree one
per row, with equal colors on both repairs. -/
structure Seed (V F Q : Type) [Fintype V] [Fintype F] [Fintype Q] (n : ℕ) where
  net : Net (Rows V F) Q
  simple : Simple net
  inside : ∀ v, deg net (.inl v) = 4
  outside : ∀ z, deg net (.inr z) = 1
  root : Q
  f : Bool → V → C
  l : F → C
  p : Bool → Witness Q
  near : Repairs net root (extend f l) p
  g : Rows V F → C
  r : Witness Q
  ok : Good net g r
  equal : ∀ i b, g (.inr (i,b)) = g (.inr (i,false))
  force : ∀ h π, Good net h π →
    n ≤ loss f (fun v => h (.inl v)) ∧
    ∃ i, ∀ b, h (.inr (i,b)) ≠ l i

def port (i : T) : C := i.succ
def other (a : C) (i : T) : C := (a + port i)
def rot (a : C) (i : C) := a + i

theorem chooseOther : ∀ a b : C, b ≠ a → ∃ i, other a i = b := by decide
theorem fresh : ∀ a i, other a i ≠ a := by decide
theorem rotInj : ∀ a, Injective (rot a) := by unfold Injective; decide
theorem portInj : Injective port := by unfold Injective; decide
theorem portNe : ∀ i, port i ≠ 0 := by decide
theorem portRange : ∀ c : C, c ≠ 0 → ∃ i, port i = c := by decide

abbrev Next (F : Type) := F × T × T
abbrev More (Q F : Type) := Q ⊕ (F × T)

def gate (i : F) (t : T) : Slot → Rows (Rows V F) (Next F)
  | (⟨0,_⟩, b) => .inl (.inr (i,b))
  | (⟨k+1,h⟩, b) => .inr ((i,t,⟨k,by omega⟩),b)

def grow (B : Net (Rows V F) Q) : Net (Rows (Rows V F) (Next F)) (More Q F)
  | .inl q, s => .inl (B q s)
  | .inr (i,t), s => gate i t s

theorem casesPort (i : C) : i = 0 ∨ ∃ k, i = port k := by
  by_cases h : i = 0
  · exact .inl h
  obtain ⟨k,e⟩ := portRange _ h
  exact .inr ⟨k,e.symm⟩

theorem simpleGrow {B : Net (Rows V F) Q} (h : Simple B) : Simple (grow B) := by
  rintro (q|⟨i,t⟩) ⟨a,b⟩ ⟨c,d⟩ e
  · exact h q (Sum.inl.inj e)
  rcases casesPort a with rfl|⟨x,rfl⟩ <;> rcases casesPort c with rfl|⟨y,rfl⟩ <;>
    simp [grow,gate,port,Fin.succ] at e ⊢ <;> simp_all

theorem oldGate (i : F) (t : T) (v : Rows V F) :
    (∃ s, gate i t s = Sum.inl v) ↔ ∃ b, v = .inr (i,b) := by
  constructor
  · rintro ⟨⟨c,b⟩,e⟩
    rcases casesPort c with rfl|⟨k,rfl⟩
    · exact ⟨b,(Sum.inl.inj e).symm⟩
    contradiction
  rintro ⟨b,rfl⟩
  exact ⟨(0,b),rfl⟩

theorem newGate (i : F) (t : T) (j : F) (u k : T) (b : Bool) :
    (∃ s, gate (V := V) i t s = .inr ((j,u,k),b)) ↔ i = j ∧ t = u := by
  constructor
  · rintro ⟨⟨c,d⟩,e⟩
    rcases casesPort c with rfl|⟨l,rfl⟩
    · contradiction
    simp [gate,port,Fin.succ] at e
    exact ⟨e.1.1,e.1.2.1⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨(port k,b),rfl⟩

theorem growDegree [Fintype F] [Fintype Q] (B : Net (Rows V F) Q) (v : Rows V F) :
    deg (grow B) (.inl v) = deg B v + Sum.elim (fun _ => 0) (fun _ => 3) v := by
  unfold deg
  rw [card_filter,Fintype.sum_sum_type,card_filter]
  congr 1
  · apply sum_congr rfl
    intro q _
    simp [Meets,grow]
  rw [Fintype.sum_prod_type]
  have step (i : F) (t : T) : Meets (grow B) (.inr (i,t)) (.inl v) ↔ ∃ b, v = .inr (i,b) :=
    oldGate i t v
  simp_rw [step]
  rcases v with v|⟨j,b⟩ <;> simp

theorem newDegree [Fintype F] [Fintype Q] (B : Net (Rows V F) Q) :
    ∀ z, deg (grow B) (.inr z) = 1 := by
  rintro ⟨⟨j,u,k⟩,b⟩
  apply card_eq_one.mpr
  refine ⟨.inr (j,u),?_⟩
  ext q
  cases q with
  | inl q => simp [Meets,grow]
  | inr z =>
    obtain ⟨i,t⟩ := z
    simp only [mem_filter,mem_univ,true_and,mem_singleton,Sum.inr.injEq,Prod.mk.injEq]
    exact newGate i t j u k b

variable [Fintype V] [Fintype F] [Fintype Q] {n : ℕ}

theorem lossStep (S : Seed V F Q n) (h : Rows V F → C)
    (hi : n ≤ loss S.f (fun v => h (.inl v))) (i : F)
    (both : ∀ b, h (.inr (i,b)) ≠ S.l i) : n + 2 ≤ loss (extend S.f S.l) h := by
  unfold loss at *
  rw [card_filter,Fintype.sum_sum_type]
  rw [card_filter] at hi
  apply Nat.add_le_add hi
  rw [Fintype.sum_prod_type]
  apply le_trans _ (single_le_sum (f := fun x : F => ∑ b : Bool,
    if extend S.f S.l false (.inr (x,b)) = extend S.f S.l true (.inr (x,b)) ∧
      h (.inr (x,b)) ≠ extend S.f S.l false (.inr (x,b)) then 1 else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ i))
  simp [extend,both]

omit [Fintype V] [Fintype F] in
theorem gateOK (w : Rows V F → C) (d : F → T → C)
    (i : F) (t : T) (diff : ∀ b, w (.inr (i,b)) ≠ d i t) (s : Slot) :
    Sum.elim w (fun z : Next F × Bool => d z.1.1 z.1.2.1) (gate i t s) ≠ rot (d i t) s.1 := by
  obtain ⟨c,b⟩ := s
  rcases casesPort c with rfl|⟨k,rfl⟩
  · simpa [gate,rot] using diff b
  exact Ne.symm (fresh (d i t) k)

def child (l : F → C) (z : Next F) := other (l z.1) z.2.1

def growSeed (S : Seed V F Q n) :
    Seed (Rows V F) (Next F) (More Q F) (n+2) := by
  let a := fun i => S.g (.inr (i,false))
  let d := fun i => other (a i) 0
  let f := extend S.f S.l
  let l := child S.l
  let p := fun b => Sum.elim (S.p b) (fun z : F × T => rot (other (S.l z.1) z.2))
  let g := Sum.elim S.g (fun z : Next F × Bool => d z.1.1)
  let r := Sum.elim S.r (fun z : F × T => rot (d z.1))
  refine ⟨grow S.net,simpleGrow S.simple,?_,newDegree _,.inl S.root,f,l,p,?_,g,r,?_,
    fun _ _ => rfl,?_⟩
  · intro w
    rw [growDegree]
    cases w with
    | inl v => simpa using S.inside v
    | inr z => simp [S.outside]
  · refine ⟨?_,S.near.2.1,?_,?_⟩
    · rintro b (q|⟨i,t⟩)
      · exact S.near.1 b q
      exact rotInj _
    · rintro b (q|⟨i,t⟩) s
      · simpa [grow,p,extend,f] using S.near.2.2.1 b q s
      have ok := gateOK (f b) (fun i t => other (S.l i) t) i t
        (fun _ => Ne.symm (fresh (S.l i) t)) s
      exact ⟨fun e => (ok e).elim,fun h => by cases h.1⟩
    · rintro (w|z)
      · simpa [grow,extend,f] using S.near.2.2.2 w
      simp [grow,extend]
  · constructor
    · rintro (q|⟨i,t⟩)
      · exact S.ok.1 q
      exact rotInj _
    rintro (q|⟨i,t⟩) s
    · exact S.ok.2 q s
    apply gateOK S.g (fun i _ => d i) i t _ s
    intro b
    rw [S.equal]
    exact Ne.symm (fresh (a i) 0)
  intro h π ok
  let w := fun v => h (.inl v)
  have old : Good S.net w (fun q => π (.inl q)) :=
    ⟨fun q => ok.1 (.inl q),fun q s => ok.2 (.inl q) s⟩
  obtain ⟨hi,i,both⟩ := S.force w _ old
  refine ⟨lossStep S w hi i both,?_⟩
  obtain ⟨t,e⟩ := chooseOther (S.l i) (w (.inr (i,false))) (both false)
  let q : More Q F := .inr (i,t)
  obtain ⟨c,m⟩ := Finite.surjective_of_injective (ok.1 q) (other (S.l i) t)
  rcases casesPort c with rfl|⟨k,rfl⟩
  · exact (ok.2 q (0,false) (m.trans e).symm).elim
  refine ⟨(i,t,k),fun b => ?_⟩
  exact fun eq => ok.2 q (port k,b) (eq.trans m.symm)

theorem layer (S : Seed V F Q n) :
    Nonempty (Seed (Rows V F) (Next F) (More Q F) (n+2)) := ⟨growSeed S⟩

abbrev Leaf := C × T

def base : Net (Rows Bool Leaf) C := fun q s =>
  if q = 1 then
    if s.1 = 0 then (if s.2 then .inr ((1,0),false) else .inl false)
    else if s.1 = 1 then (if s.2 then .inr ((1,0),true) else .inl true)
    else if s.1 = 2 then .inr ((1,1),s.2)
    else .inr ((1,2),s.2)
  else match s.1 with
    | ⟨0,_⟩ => .inl s.2
    | ⟨k+1,_⟩ => .inr ((q,⟨k,by omega⟩),s.2)

def oldLeaf (z : Leaf) : C := if z = (1,0) then 0 else z.1
def start (b v : Bool) : C := if v = b then 0 else 1
def init (b : Bool) : Witness C :=
  ![![0,1,2,3],if b then ![2,1,0,3] else ![1,2,0,3],![2,0,1,3],![3,0,1,2]]
def goal : Rows Bool Leaf → C := Sum.elim (fun _ => 1)
  (fun z => if z.1 = (1,1) then 0 else oldLeaf z.1)
def answer : Witness C :=
  ![![0,1,2,3],![2,3,1,0],![2,0,1,3],![3,0,1,2]]

theorem baseForce {h : Rows Bool Leaf → C} {π} (ok : Good base h π) :
    ∃ i, ∀ b, h (.inr (i,b)) ≠ oldLeaf i := by
  by_cases z : ∃ x, h (.inl x) ≠ 1
  · obtain ⟨x,ne⟩ := z
    let q := h (.inl x)
    obtain ⟨c,e⟩ := Finite.surjective_of_injective (ok.1 q) q
    rcases casesPort c with rfl|⟨k,rfl⟩
    · exact (ok.2 q (0,x) (by simp [base,q,ne,e])).elim
    refine ⟨(q,k),fun b => ?_⟩
    have inc : base q (port k,b) = .inr ((q,k),b) := by
      simp [base,show q ≠ 1 from ne,port,Fin.succ]
    have a := ok.2 q (port k,b)
    simp only [inc,e] at a
    simpa [oldLeaf,show q ≠ 1 from ne] using a
  push Not at z
  obtain ⟨c,e⟩ := Finite.surjective_of_injective (ok.1 1) 1
  have split : ∀ d : C, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by decide
  rcases split c with rfl|rfl|rfl|rfl
  · exact (ok.2 1 (0,false) ((z false).trans e.symm)).elim
  · exact (ok.2 1 (1,false) ((z true).trans e.symm)).elim
  · exact ⟨(1,1),fun b m => ok.2 1 (2,b) (m.trans e.symm)⟩
  exact ⟨(1,2),fun b m => ok.2 1 (3,b) (m.trans e.symm)⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
def firstSeed : Seed Bool Leaf C 0 := by
  refine ⟨base,?_,?_,?_,0,start,oldLeaf,init,?_,goal,answer,?_,fun _ _ => rfl,
    fun _ _ ok => ⟨Nat.zero_le _,baseForce ok⟩⟩
  · unfold Simple Injective; decide
  · intro v
    have m : ∀ v q, ∃ s, base q s = .inl v := by decide
    simp [deg,Meets,m]
  · intro z
    have m : ∀ z q, (∃ s, base q s = .inr z) ↔ q = z.1.1 := by decide
    apply card_eq_one.mpr
    exact ⟨z.1.1,by ext; simp [Meets,m]⟩
  · unfold Repairs Injective; decide
  · unfold Good Injective; decide

theorem seed : Nonempty (Seed Bool Leaf C 0) := ⟨firstSeed⟩

end Reopen
