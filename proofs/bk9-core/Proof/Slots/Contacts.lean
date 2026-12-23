import Slots.Pools
import Mathlib.Combinatorics.SimpleGraph.Clique

/-! # A353 v2 XV §§1–2. Terminal exclusions in the ambient graph -/

namespace BK9.V3.Slots

open Finset SimpleGraph

variable {S N V : Type*} [DecidableEq V]

def triangular (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∃ T ⊆ A, G.IsNClique 3 T

noncomputable def contacts (G : SimpleGraph V) (H : Finset V) (x : V) : Finset V := by
  classical
  exact H.filter (G.Adj x)

/-- Terminal pairs are drawn from the whole family, including pairs with a
protected end. A witness need only be supplied for the paired state. -/
structure Displays (G : SimpleGraph V) (R : Restriction S N V) where
  pair : S → V → V → Prop
  symm : ∀ s x y, pair s x y → pair s y x
  apart : ∀ s x y, pair s x y → x ≠ y ∧ ¬ G.Adj x y
  unique : ∀ n x, x ∈ R.family.pool n → ∀ s t y z, pair s x y → pair t x z → y = z
  clique : ∀ n, G.IsClique (R.family.pool n : Set V)
  saturated : ∀ s x, R.moving s x → (contacts G (R.H s) x).card ≤ 5
  current_four : ∀ s n x, R.family.high s n x → (R.site n).seven = true →
    4 ≤ ((R.site n).carrier \ R.H s).card
  tip : ∀ n x, x ∈ R.family.pool n → ∀ s y, pair s x y →
    R.moving s x ∧ ∃ T ⊆ contacts G (R.H s) x, G.IsNClique 3 T ∧
      Disjoint T (R.family.pool n)
  plain : N → V → Prop
  plain_rows : ∀ n x, x ∈ R.family.pool n → plain n x →
    R.family.occupancy n = 2 ∧ ∃ A : Finset V, A.card = 4 ∧
      Disjoint A (R.family.pool n) ∧ ¬ triangular G A ∧
      ∀ s, R.moving s x → A ⊆ contacts G (R.H s) x
  strength : V → Prop

namespace Displays
open scoped Classical

variable {G : SimpleGraph V} {R : Restriction S N V} (D : Displays G R)

def partner (x y : V) : Prop := ∃ s, D.pair s x y

/-- Red means a terminal partner outside the moving pools. -/
def red (x : V) : Prop := ∃ y, D.partner x y ∧ ∀ n, y ∉ R.family.pool n

def emptyAt (G : SimpleGraph V) (R : Restriction S N V) (n : N) (x : V) : Prop :=
  R.family.occupancy n = 3 ∧ (∃ s, R.moving s x) ∧
    ∀ T, G.IsNClique 3 T → (∀ v ∈ T, G.Adj x v) → ¬ Disjoint T (R.site n).carrier

include D in
theorem outside_bound (s : S) (n : N) (x : V) (high : R.family.high s n x)
    (two : R.family.occupancy n = 2) :
    ((contacts G (R.H s) x) \ R.family.pool n).card ≤ 4 := by
  have hx := R.family.high_mem s n x high
  have num := R.family.size s n
  have er := card_erase_add_one hx
  obtain ⟨y, hy⟩ := card_pos.mp
    (show 0 < ((R.family.occupied s n).erase x).card by omega)
  obtain ⟨ne, mem⟩ := mem_erase.mp hy
  have hp := (R.family.within s n) mem
  have adj := D.clique n high.2 hp ne.symm
  have inside : y ∈ contacts G (R.H s) x :=
    mem_filter.mpr ⟨(mem_inter.mp mem).2, adj⟩
  have pos := card_pos.mpr
    (show (contacts G (R.H s) x ∩ R.family.pool n).Nonempty from
      ⟨y, mem_inter.mpr ⟨inside, hp⟩⟩)
  have total := card_sdiff_add_card_inter (contacts G (R.H s) x) (R.family.pool n)
  have sat := D.saturated s x high.1
  omega

theorem plain_unpaired (n : N) (x : V) (mem : x ∈ R.family.pool n)
    (plain : D.plain n x) (y : V) : ¬ D.partner x y := by
  rintro ⟨s, pair⟩
  obtain ⟨two, A, size, disj, free, fixed⟩ := D.plain_rows n x mem plain
  obtain ⟨high, T, sub, triangle, ext⟩ := D.tip n x mem s y pair
  have cover : A = contacts G (R.H s) x \ R.family.pool n :=
    eq_of_subset_of_card_le
      (fun v hv => mem_sdiff.mpr ⟨fixed s high hv, disjoint_left.mp disj hv⟩)
      (by rw [size]; exact D.outside_bound s n x ⟨high, mem⟩ two)
  apply free
  rw [cover]
  exact ⟨T, fun v hv => mem_sdiff.mpr ⟨sub hv, disjoint_left.mp ext hv⟩, triangle⟩

theorem empty_unpaired (n : N) (x : V) (mem : x ∈ R.family.pool n)
    (empty : emptyAt G R n x) (y : V) : ¬ D.partner x y := by
  rintro ⟨s, pair⟩
  obtain ⟨full, _, free⟩ := empty
  obtain ⟨high, T, sub, triangle, ext⟩ := D.tip n x mem s y pair
  have seven : (R.site n).seven = true := by
    rcases R.pool_sizes n with h | h
    · exact h.1
    omega
  have four := D.current_four s n x ⟨high, mem⟩ seven
  have num := R.family.size s n
  have order := (R.site n).order
  simp [seven] at order
  have total := card_sdiff_add_card_inter (R.site n).carrier (R.H s)
  have eq : R.family.occupied s n = (R.site n).carrier ∩ R.H s :=
    eq_of_subset_of_card_le
      (inter_subset_inter (Subset.trans inter_subset_left (R.site n).ref_sub) (Subset.refl _))
      (by omega)
  apply free T triangle (fun v hv => (mem_filter.mp (sub hv)).2)
  apply Finset.disjoint_left.mpr
  intro v hv hc
  have hit : v ∈ R.family.occupied s n := by
    rw [eq]
    exact mem_inter.mpr ⟨hc, (mem_filter.mp (sub hv)).1⟩
  exact disjoint_left.mp ext hv (R.family.within s n hit)

noncomputable def node (n : N) : Node (R.family.pool n) (R.family.occupancy n) := by
  classical
  refine {
    seven := (R.site n).seven
    sizes := R.pool_sizes n
    red := (R.family.pool n).filter D.red
    plain := (R.family.pool n).filter (D.plain n)
    strong := (R.family.pool n).filter fun x => D.red x ∧ D.strength x
    empty := (R.family.pool n).filter (emptyAt G R n)
    red_sub := filter_subset _ _
    strong_sub := ?_
    plain_sub := ?_
    empty_sub := ?_
  }
  · intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.1⟩
  · intro x hx
    obtain ⟨mem, plain⟩ := mem_filter.mp hx
    refine mem_sdiff.mpr ⟨mem, fun h => ?_⟩
    obtain ⟨y, pair, _⟩ := (mem_filter.mp h).2
    exact D.plain_unpaired n x mem plain y pair
  intro x hx
  obtain ⟨mem, empty⟩ := mem_filter.mp hx
  refine mem_sdiff.mpr ⟨mem, fun h => ?_⟩
  obtain ⟨y, pair, _⟩ := (mem_filter.mp h).2
  exact D.empty_unpaired n x mem empty y pair

theorem eligible {n m : N} {x y : V} (hx : x ∈ R.family.pool n)
    (hy : y ∈ R.family.pool m) (pair : D.partner x y) :
    x ∈ (D.node n).eligible := by
  have nr : ¬ D.red x := by
    rintro ⟨z, ⟨t, p⟩, outside⟩
    obtain ⟨s, q⟩ := pair
    exact outside m (D.unique n x hx s t y z q p ▸ hy)
  have np : ¬ D.plain n x := fun h => D.plain_unpaired n x hx h y pair
  have ne : ¬ emptyAt G R n x := fun h => D.empty_unpaired n x hx h y pair
  simp [Node.eligible, node, hx, nr, np, ne]

end Displays

end BK9.V3.Slots
