import TripleDeficit
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! Simultaneous charging in the fourth-color Hall problem. We work
on an inclusion-minimal maximizing set of rows A with deficiency d+1.
The complements of the tight sets below need not be disjoint. Their
missing slots, when charged at a largest tight set, are disjoint. -/

namespace TripleDeficit
open Finset
variable {R S : Type*} [DecidableEq R] [DecidableEq S]
  {N : R → Finset S} {A Y Z X : Finset R} {d : ℕ} {x : R} {s : S}

def Window (N : R → Finset S) (A : Finset R) (d : ℕ) (x : R) (Y : Finset R) :=
  Tight N A d Y ∧ x ∉ Y ∧ (∃ y ∈ A, y ≠ x ∧ y ∉ Y)

def Largest (N : R → Finset S) (A : Finset R) (d : ℕ) (x : R) (Y : Finset R) :=
  Window N A d x Y ∧ ∀ Z, Window N A d x Z → Z.card ≤ Y.card

def lost (N : R → Finset S) (X Y : Finset R) := X.biUnion N \ Y.biUnion N

omit [DecidableEq R] in
theorem chooseLargest (h : ∃ Z, Window N A d x Z) :
    ∃ Y, Largest N A d x Y := by
  classical
  obtain ⟨Z,m⟩ := h
  let F := A.powerset.filter (Window N A d x)
  obtain ⟨Y,a,b⟩ := exists_max_image F card
    ⟨Z,mem_filter.mpr ⟨mem_powerset.mpr m.1.1.1,m⟩⟩
  exact ⟨Y,(mem_filter.mp a).2,fun V v => b V (mem_filter.mpr
    ⟨mem_powerset.mpr v.1.1.1,v⟩)⟩

omit [DecidableEq R] in
theorem hasWindow (h : Witnessed N A d x s) : ∃ Z, Window N A d x Z := by
  obtain ⟨y,m,n,_,Z,t,a,b,_⟩ := h
  exact ⟨Z,t,a,y,m,n,b⟩

theorem two_users (top : Top N A d) (m : x ∈ A) (h : s ∈ N x) :
    ∃ y ∈ A, y ≠ x ∧ s ∈ N y := by
  by_contra! no
  have inc : (A.erase x).biUnion N ⊆ (A.biUnion N).erase s := by
    intro t mt
    obtain ⟨r,mr,e⟩ := mem_biUnion.mp mt
    obtain ⟨n,u⟩ := mem_erase.mp mr
    exact mem_erase.mpr ⟨fun he => no r u n (he ▸ e),mem_biUnion.mpr ⟨_,u,e⟩⟩
  have le := card_le_card inc
  have b := top.2 _ (erase_ssubset m)
  rw [card_erase_of_mem m] at b
  rw [card_erase_of_mem (mem_biUnion.mpr ⟨x,m,h⟩)] at le
  have pos := card_pos.mpr (show (A.biUnion N).Nonempty from ⟨s,mem_biUnion.mpr ⟨_,m,h⟩⟩)
  have := top.1
  omega

theorem encloses (top : Top N A d) (m : x ∈ A) (l : Largest N A d x Y)
    (_h : s ∈ N x) (no : s ∉ Y.biUnion N) (tz : Tight N A d Z) (n : x ∉ Z)
    {y : R} (my : y ∈ A) (ne : y ≠ x) (e : s ∈ N y) (ny : y ∉ Z) :
    Z ⊆ Y := by
  have p := proper_of_miss (union_subset l.1.1.1.1 tz.1.1) m
    (show x ∉ Y ∪ Z by simp [l.1.2.1,n])
  have yout : y ∉ Y := fun a => no (mem_biUnion.mpr ⟨_,a,e⟩)
  have limit := l.2 (Y ∪ Z) ⟨join top l.1.1 tz p,by simp [l.1.2.1,n],
    y,my,ne,by simp [yout,ny]⟩
  exact union_eq_left.mp (eq_of_subset_of_card_le subset_union_left limit).symm

theorem visible (top : Top N A d) (m : x ∈ A) (l : Largest N A d x Y)
    (h : s ∈ N x) (w : Witnessed N A d x s) : s ∈ Y.biUnion N := by
  by_contra no
  obtain ⟨y,my,ne,e,Z,t,n,ny,b⟩ := w
  exact no (biUnion_subset_biUnion_of_subset_left N
    (encloses top m l h no t n my ne e ny) b)

theorem separates (top : Top N A d) (sub : X ⊆ A)
    (large : ∀ r ∈ X, Largest N A d r Y)
    (h : s ∈ lost N X Y) (tz : Tight N A d Z) (miss : s ∉ Z.biUnion N) :
    Z ⊆ Y := by
  obtain ⟨b,no⟩ := mem_sdiff.mp h
  obtain ⟨r,mr,e⟩ := mem_biUnion.mp b
  obtain ⟨y,my,n,ey⟩ := two_users top (sub mr) e
  exact encloses top (sub mr) (large r mr) e no tz
    (fun a => miss (mem_biUnion.mpr ⟨_,a,e⟩)) my n ey
    (fun a => miss (mem_biUnion.mpr ⟨_,a,ey⟩))

theorem pay (top : Top N A d) (t : Tight N A d Y) (sub : X ⊆ A)
    (dis : Disjoint Y X) :
    X.card ≤ (lost N X Y).card + 1 ∧
    (Y ∪ X ≠ A → X.card ≤ (lost N X Y).card) := by
  have v : (Y ∪ X).biUnion N = Y.biUnion N ∪ lost N X Y := by
    rw [union_biUnion,lost]
    ext a
    simp only [mem_union, mem_sdiff]
    tauto
  have count : ((Y ∪ X).biUnion N).card =
      (Y.biUnion N).card + (lost N X Y).card := by
    rw [v,card_union_of_disjoint]
    exact disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a
  have c := card_union_of_disjoint dis
  have a := top.1
  have b := t.2
  by_cases h : Y ∪ X = A
  · rw [h] at c count
    exact ⟨by omega,fun n => (n h).elim⟩
  have k := top.2 _ (show Y ∪ X ⊂ A from ⟨union_subset t.1.1 sub,fun l => h (Subset.antisymm (union_subset t.1.1 sub) l)⟩)
  omega


omit [DecidableEq R] in
/-- The clean rows with no window do not use a slot charged by any
other group. Any such slot would give them a window as well. -/
theorem clear (m : x ∈ A) (h : ¬ ∃ Z, Window N A d x Z)
    {y : R} (my : y ∈ A) (l : Largest N A d y Y) :
    x ∈ Y := by
  by_contra no
  apply h
  refine ⟨Y,l.1.1,no,?_⟩
  by_cases e : x = y
  · subst x; exact l.1.2.2
  exact ⟨y,my,Ne.symm e,l.1.2.1⟩

theorem apart {V : Finset R} (top : Top N A d)
    (sub : X ⊆ A) (sub' : V ⊆ A)
    (large : ∀ r ∈ X, Largest N A d r Y)
    (large' : ∀ r ∈ V, Largest N A d r Z) (ne : Y ≠ Z) :
    Disjoint (lost N X Y) (lost N V Z) := by
  apply disjoint_left.mpr
  intro s h k
  obtain ⟨r,mr,_⟩ := mem_biUnion.mp (mem_sdiff.mp h).1
  obtain ⟨t,mt,_⟩ := mem_biUnion.mp (mem_sdiff.mp k).1
  exact ne (Subset.antisymm
    (separates top sub' large' k (large r mr).1.1 (mem_sdiff.mp h).2)
    (separates top sub large h (large' t mt).1.1 (mem_sdiff.mp k).2))

/-- If all the other contacts have tight witnesses, the bill for
the entire group consists of ordinary slots. -/
theorem ordinary (top : Top N A d) (sub : X ⊆ A)
    (large : ∀ r ∈ X, Largest N A d r Y)
    (O : Finset S) (known : ∀ r ∈ X, ∀ i ∈ N r, i ∉ O → Witnessed N A d r i) :
    lost N X Y ⊆ O := by
  intro i h
  obtain ⟨m,n⟩ := mem_sdiff.mp h
  obtain ⟨r,mr,e⟩ := mem_biUnion.mp m
  exact Classical.byContradiction fun no =>
    n (visible top (sub mr) (large r mr) e (known r mr i e no))

/-- In the only case where an extra unit is needed, every user
in A of a charged slot lies in the group. -/
theorem inside (eq : Y ∪ X = A) (l : s ∈ lost N X Y)
    (m : x ∈ A) (h : s ∈ N x) : x ∈ X := by
  rw [← eq] at m
  exact (mem_union.mp m).resolve_left fun y => (mem_sdiff.mp l).2 (mem_biUnion.mpr ⟨_,y,h⟩)

/-- Local payment. The forest bound concerns just the full ordinary
slots of unspent groups. A full spent slot has six distinct users. -/
theorem group_bound (top : Top N A d) (t : Tight N A d Y) (sub : X ⊆ A)
    (dis : Disjoint Y X) (many : Y ∪ X = A → 2 ≤ X.card)
    {r a gap loss : ℕ} (counted : (lost N X Y).card = r + a)
    (forest : Y ∪ X = A → gap = 0 → 2*r < X.card)
    (six : Y ∪ X = A → 0 < a → 6 ≤ X.card+loss) :
    3*X.card ≤ 3*r+4*a+3*gap+loss := by
  obtain ⟨p,q⟩ := pay top t sub dis
  by_cases all : Y ∪ X = A
  · by_cases g : gap = 0
    · have sizes := many all
      have lower := forest all g
      have more := six all
      omega
    omega
  have := q all
  omega

/-- Summing the disjoint group bounds. U is the set of rows without
a window, and r0,a0 count the ordinary slots they actually use. -/
theorem total {b r a n D sig gap loss : ℕ}
    {w u rw aw r0 a0 : ℕ}
    (size : n = 2*b+r+a+D)
    (singles : sig+3*D+gap+loss ≤ 2*b+3*a)
    (rows : n ≤ sig+w+u)
    (slots : rw+r0 ≤ r) (spent : aw+a0 ≤ a)
    (windows : 3*w ≤ 3*rw+4*aw+3*gap+loss)
    (rest : u ≤ r0+2*a0) :
    12*D+2*loss ≤ 10*a+2*a0 ∧ 6*D+loss ≤ 6*a ∧
      (D = a → a0 = a ∧ u = r0+2*a0) := by omega

theorem equality_case {A U : Finset R} {D r0 a0 : ℕ}
    (top : Top N A D) (sub : U ⊆ A) (rows : U.card = r0+2*a0)
    (slots : (U.biUnion N).card = r0+a0) (eq : a0 = D+1) : U = A := by
  by_contra ne
  have h := top.2 U ⟨sub,fun k => ne (Subset.antisymm sub k)⟩
  omega


/-- If the number of rows in a minimal maximizing set drops by two
when a mark slot is spent, its deficiency drops by at most one. -/
theorem step_floor {n t p q D E : ℕ} (base : n = t+D)
    (pair : p+2 = n) (slot : q+1 ≤ t) (remaining : p ≤ q+E) :
    D ≤ E+1 := by omega

/-- The strict density input uses the Ore exclusion and the fact
that equality would retain all three ports and all edges. -/
theorem floor_four {p t D : ℕ} (seven : 7 ≤ t)
    (density : 6*t < 4*p+2) (matched : p ≤ t+D) : 4 ≤ D := by omega

theorem floor_five_eq {p t c : ℕ} (seven : 7 ≤ t)
    (density : 6*t < 4*p+2) (contacts : p ≤ t+c)
    (sevenCheck : t = 7 → p = 11 → c ≠ 4)
    (eightCheck : t = 8 → p = 12 → c ≠ 4) :
    5 ≤ c := by omega

/-- Size of a counterexample given the initial mark count, Hall
capacity, the successive decreases and the terminal inequalities. -/
theorem size_bound {m b D d a : ℕ} (marks : 4*b+D ≤ 2*m)
    (capacity : 3*D ≤ 2*b)
    (drops : d+a ≤ D) (floor : 4 ≤ d)
    (bound : d ≤ a) (on_eq : d = a → 5 ≤ a) :
    9 ≤ D ∧ 14 ≤ b ∧ 33 ≤ m ∧ 198 ≤ 6*m := by omega

#print axioms apart
#print axioms visible
#print axioms group_bound
#print axioms total
#print axioms equality_case
#print axioms floor_four
#print axioms floor_five_eq
#print axioms size_bound
end TripleDeficit
