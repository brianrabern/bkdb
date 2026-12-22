import Branch.Select

/-! Bookkeeping for the intervals of nested-012-v2. An exchange outside R carries one unit on an ordinary high edge. Only the local balance at degree-two vertices is needed. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {T P : Finset V} {x y h : V}

variable {X Y Z R A B : Finset V} {a b c u v w t z : V}


structure Rail (E : Finset (Finset V)) (x y : V) : Prop where
  left : High E x
  right : High E y
  ed : OAdj E x y

theorem Rail.rev (r : Rail E x y) : Rail E y x := ⟨r.right,r.left,r.ed.symm⟩
theorem Rail.ne (r : Rail E x y) : x ≠ y := r.ed.1
theorem Rail.eq (k : Chain E) (r : Rail E x y) (s : Rail E x z) (t : Rail E x w)
    (a : y ≠ z) (b : y ≠ w) : z = w := by
  by_contra c
  exact k.two r.left r.right s.right t.right r.ed s.ed t.ed a b c

def bit (X : Finset V) (x : V) : ℤ := if x ∈ X then 1 else 0

theorem bit_out (n : x ∉ X) : bit X x = 0 := by simp [bit,n]
theorem bit_in (n : x ∈ X) : bit X x = 1 := by simp [bit,n]

structure Flow (E : Finset (Finset V)) (R X Y : Finset V) (f : V → V → ℤ) : Prop where
  anti : ∀ a b, f a b + f b a = 0
  stop : ∀ a ∈ R, ∀ b, f a b = 0
  net : ∀ {a b c}, a ∉ R → Rail E a b → Rail E a c → b ≠ c →
    bit Y a = bit X a + f a b + f a c

def Linked (E : Finset (Finset V)) (R X Y : Finset V) : Prop :=
  ∃ f, Flow E R X Y f

theorem Linked.refl : Linked E R X X := by
  exact ⟨fun _ _ => 0,fun _ _ => by simp,fun _ _ _ => rfl,fun _ _ _ _ => by simp⟩

theorem Linked.symm (h : Linked E R X Y) : Linked E R Y X := by
  obtain ⟨f,l⟩ := h
  refine ⟨fun a b => -f a b,?_,?_,?_⟩
  · intro a b
    have := l.anti a b
    omega
  · intro a m b
    simp [l.stop a m b]
  · intro a b c n r s e
    have := l.net n r s e
    omega

theorem Linked.trans (h : Linked E R X Y) (k : Linked E R Y Z) : Linked E R X Z := by
  obtain ⟨f,l⟩ := h
  obtain ⟨g,t⟩ := k
  refine ⟨fun a b => f a b + g a b,?_,?_,?_⟩
  · intro a b
    have := l.anti a b
    have := t.anti a b
    omega
  · intro a m b
    simp [l.stop a m b,t.stop a m b]
  · intro a b c n r s e
    have := l.net n r s e
    have := t.net n r s e
    omega

def shift (X : Finset V) (x t : V) := insert x (X.erase t)

theorem mem_shift : a ∈ shift X x t ↔ a = x ∨ a ≠ t ∧ a ∈ X := by simp [shift]

theorem Linked.group (u : x ∈ R) (v : t ∈ R) : Linked E R X (shift X x t) := by
  refine ⟨fun _ _ => 0,fun _ _ => by simp,fun _ _ _ => rfl,?_⟩
  intro a b c n _ _ _
  simp [bit,mem_shift,show a ≠ x from fun e => n (e ▸ u),show a ≠ t from fun e => n (e ▸ v)]

def pulse (x t a b : V) : ℤ :=
  (if a = x ∧ b = t then 1 else 0) - (if a = t ∧ b = x then 1 else 0)

theorem pulse_at (k : Chain E) (r : Rail E x t) (p : Rail E x a)
    (q : Rail E x b) (e : a ≠ b) : pulse x t x a + pulse x t x b = 1 := by
  by_cases n : a = t
  · subst a
    simp [pulse,r.ne,e.symm]
  have eq := Rail.eq k p q r e n
  simp [pulse,r.ne,eq,n]

theorem shifted (k : Chain E) (r : Rail E x t) (u : x ∉ R) (v : t ∉ R)
    (a : x ∉ X) (b : t ∈ X) : Flow E R X (shift X x t) (pulse x t) := by
  constructor
  · intro i j
    simp only [pulse,and_comm]
    ring
  · intro i m j
    simp [pulse, show i ≠ x from fun h => u (h ▸ m),show i ≠ t from fun h => v (h ▸ m)]
  · intro i j l _ p q e
    by_cases h : i = x
    · subst i
      rw [bit_in (mem_shift.mpr (Or.inl rfl)),bit_out a]
      have := pulse_at k r p q e
      omega
    by_cases g : i = t
    · subst i
      rw [bit_out (by simp [mem_shift,h]),bit_in b]
      have := pulse_at k r.rev p q e
      unfold pulse at *
      omega
    simp [pulse,h,g,bit,mem_shift]

end BK9.Branch
