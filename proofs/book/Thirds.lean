import SecondSplit

/-! # The exceptional high edges

Aim for a colour occurring a number of times not divisible by
three. With five of the six entries fixed, at most one choice at
the last entry can fail.
-/
namespace ThreeEdges.Forest
open Finset ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {U : Finset V} {b f : V → Bool} {x : V}

def Safe (U : Finset V) (c : V → Colour) :=
  ∃ a, ¬ 3 ∣ (U.filter fun y => c y = a).card

omit [DecidableEq V] in
theorem Safe.congr {c d : V → Colour} (ok : Safe U c) (same : ∀ x ∈ U, d x = c x) :
    Safe U d := by
  obtain ⟨a,n⟩ := ok
  refine ⟨a,?_⟩
  rwa [filter_congr (show ∀ x ∈ U, d x = a ↔ c x = a from fun x i => by rw [same x i])]

omit [DecidableEq V] in
theorem halves (U : Finset V) (b f : V → Bool) (i j : Bool) :
    (U.filter fun y => (b y,f y) = (i,j)).card +
    (U.filter fun y => (b y,f y) = (i,!j)).card = (group U b i).card := by
  simpa only [group,filter_filter,Prod.mk.injEq] using counts (group U b i) f j

omit [DecidableEq V] in
theorem safe (size : U.card = 6) (s : Split U b)
    (k : EvenSplit U b → ∃ x ∈ U, ∃ y ∈ U, b x = b y ∧ f x ≠ f y) :
    Safe U (fun x => (b x,f x)) := by
  by_contra h
  have div (i j) : 3 ∣ (U.filter fun y => (b y,f y) = (i,j)).card :=
    of_not_not fun n => h ⟨(i,j),n⟩
  have eq : EvenSplit U b := by
    intro i
    have u := dvd_add (div i true) (div i (!true))
    rw [halves] at u
    have := counts U b i
    have := group_lt s i
    have := group_lt s (!i)
    omega
  obtain ⟨x,a,y,d,z,n⟩ := k eq
  have pos (v) (m : v ∈ U) :
      0 < (U.filter fun u => (b u,f u) = (b v,f v)).card :=
    card_pos.mpr ⟨v,mem_filter.mpr ⟨m,rfl⟩⟩
  have e : f y = !f x := (show ∀ i j : Bool, i ≠ j → j = !i by decide) _ _ n
  have p := Nat.le_of_dvd (pos x a) (div _ _)
  have q := Nat.le_of_dvd (pos y d) (div _ _)
  rw [← z,e] at q
  have w := halves U b f (b x) (f x)
  rw [eq (b x)] at w
  omega

theorem last (m : x ∈ U) (c : V → Colour) (i : Bool) :
    ∃ j, Safe U (Function.update c x (i,j)) := by
  let C := (U.erase x).filter fun y => c y = (i,false)
  let F := fun j : Bool => U.filter fun y => Function.update c x (i,j) y = (i,false)
  have eq (j : Bool) : F j = if j then C else insert x C := by
    ext y
    by_cases n : y = x
    · subst y;cases j <;> simp [F,C,m]
    cases j <;> simp [F,C,n]
  by_contra! bad
  have u (j : Bool) : 3 ∣ (F j).card :=
    of_not_not fun n => bad j ⟨(i,false),n⟩
  have k := u false
  have l := u true
  have out : x ∉ C := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
  simp only [eq,ite_true,Bool.false_eq_true,ite_false,card_insert_of_notMem out] at k l
  omega

/-- A previously untouched even split becomes a two-four split.
The second bit at the changed vertex is completely free. -/
theorem safe_turn (m : x ∈ U) (k : EvenSplit U b) (c : V → Colour)
    (old : ∀ y ∈ U, (c y).1 = b y) (j : Bool) :
    Safe U (Function.update c x (!b x,j)) := by
  let d := Function.update c x (!b x,j)
  have h (v) (a : v ∈ U) : (d v).1 = turn b x v := by
    by_cases e : v = x
    · subst v;simp [d,turn]
    simp [d,turn,e,old _ a]
  have size : U.card = 6 := by
    have t := counts U b true
    rw [k _,k _] at t
    exact t.symm
  have l := turn_success m k
  have p := safe (f := fun y => (d y).2) size l.1 (fun z => (l.2 z).elim)
  exact p.congr fun y a => Prod.ext (h y a) rfl

end ThreeEdges.Forest
