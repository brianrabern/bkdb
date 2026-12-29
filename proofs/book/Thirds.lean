import SecondSplit

/-! # The exceptional high edges

Aim for a colour occurring a number of times not divisible by
three. With all but one name fixed, at most one choice at
the last entry can fail.
-/
namespace ThreeEdges.Forest
open Finset ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {U : Bag V} {b f : V → Bool} {x : V}

def Safe (U : Bag V) (c : V → Colour) :=
  ∃ a, ¬ 3 ∣ U.mass (U.s.filter fun y => c y = a)

omit [DecidableEq V] in
theorem Safe.congr {c d : V → Colour} (ok : Safe U c) (same : ∀ x ∈ U.s, d x = c x) :
    Safe U d := by
  obtain ⟨a,n⟩ := ok
  refine ⟨a,?_⟩
  rwa [filter_congr (show ∀ x ∈ U.s, d x = a ↔ c x = a from fun x i => by rw [same x i])]

omit [DecidableEq V] in
theorem halves (U : Bag V) (b f : V → Bool) (i j : Bool) :
    U.mass (U.s.filter fun y => (b y,f y) = (i,j)) +
    U.mass (U.s.filter fun y => (b y,f y) = (i,!j)) = U.mass (group U.s b i) := by
  simpa only [group,filter_filter,Prod.mk.injEq] using U.counts (group U.s b i) f j

omit [DecidableEq V] in
theorem safe (size : U.mass U.s = 6) (s : Split U.s b)
    (k : EvenSplit U b → ∃ x ∈ U.s, ∃ y ∈ U.s, b x = b y ∧ f x ≠ f y) :
    Safe U (fun x => (b x,f x)) := by
  by_contra h
  have div (i j) : 3 ∣ U.mass (U.s.filter fun y => (b y,f y) = (i,j)) :=
    of_not_not fun n => h ⟨(i,j),n⟩
  have eq : EvenSplit U b := by
    intro i
    have u := dvd_add (div i true) (div i (!true))
    rw [halves] at u
    have := U.counts U.s b i
    have pos (l : Bool) : 0 < U.mass (group U.s b l) := by
      obtain ⟨x,a,y,r,n⟩ := s
      by_cases h : b x = l
      · exact U.positive (mem_filter.mpr ⟨a,h⟩) a
      have z : b y = l := (show ∀ p q r : Bool, p ≠ q → p ≠ r → q = r by decide) _ _ _ n h
      exact U.positive (mem_filter.mpr ⟨r,z⟩) r
    have := pos i
    have := pos (!i)
    omega
  obtain ⟨x,a,y,d,z,n⟩ := k eq
  have pos (v) (m : v ∈ U.s) :
      0 < U.mass (U.s.filter fun u => (b u,f u) = (b v,f v)) :=
    U.positive (mem_filter.mpr ⟨m,rfl⟩) m
  have e : f y = !f x := (show ∀ i j : Bool, i ≠ j → j = !i by decide) _ _ n
  have p := Nat.le_of_dvd (pos x a) (div _ _)
  have q := Nat.le_of_dvd (pos y d) (div _ _)
  rw [← z,e] at q
  have w := halves U b f (b x) (f x)
  rw [eq (b x)] at w
  omega

theorem last (m : x ∈ U.s) (c : V → Colour) (i : Bool) :
    ∃ j, Safe U (Function.update c x (i,j)) := by
  let C := (U.s.erase x).filter fun y => c y = (i,false)
  let F := fun j : Bool => U.s.filter fun y => Function.update c x (i,j) y = (i,false)
  have eq (j : Bool) : F j = if j then C else insert x C := by
    ext y
    by_cases n : y = x
    · subst y;cases j <;> simp [F,C,m]
    cases j <;> simp [F,C,n]
  by_contra! bad
  have u (j : Bool) : 3 ∣ U.mass (F j) :=
    of_not_not fun n => bad j ⟨(i,false),n⟩
  have k := u false
  have l := u true
  have out : x ∉ C := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
  simp only [eq,ite_true,Bool.false_eq_true,ite_false,Bag.mass,sum_insert out] at k l
  have := U.small x
  have := (U.pos x).mp m
  omega

/-- A previously untouched even split becomes an unequal split.
The second bit at the changed vertex is completely free. -/
theorem safe_turn (m : x ∈ U.s) (k : EvenSplit U b) (c : V → Colour)
    (old : ∀ y ∈ U.s, (c y).1 = b y) (j : Bool) :
    Safe U (Function.update c x (!b x,j)) := by
  let d := Function.update c x (!b x,j)
  have h (v) (a : v ∈ U.s) : (d v).1 = turn b x v := by
    by_cases e : v = x
    · subst v;simp [d,turn]
    simp [d,turn,e,old _ a]
  have size : U.mass U.s = 6 := by
    have t := U.counts U.s b true
    rw [k _,k _] at t
    exact t.symm
  have l := turn_success m k
  have p := safe (f := fun y => (d y).2) size l.1 (fun z => (l.2 z).elim)
  exact p.congr fun y a => Prod.ext (h y a) rfl

end ThreeEdges.Forest
