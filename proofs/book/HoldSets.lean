import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Separating conflicts by maximal sets of holds

A hold prescribes a side for a vertex. No edge set is chosen.
Adding holds can only remove conflicts. On the indices still involved in
conflicts allow at most one surplus and one deficit. One maximum suffices.
-/

namespace ThreeEdges
open Finset
variable {V I : Type} [DecidableEq V] [DecidableEq I]

abbrev Holds (V : Type) := Finset (V × Bool)
namespace Holds

def unit (i k : I) : ℤ := if k = i then 1 else 0

def net (index : V → I) (H : Holds V) (i : I) : ℤ :=
  ∑ z ∈ H, if z.2 then unit (index z.1) i else -unit (index z.1) i

def Balanced (index : V → I) (H : Holds V) :=
  ∀ i, -1 ≤ net index H i ∧ net index H i ≤ 1

def add (H : Holds V) (x y : V) := insert (x,true) (insert (y,false) H)

variable {index : V → I} {H K : Holds V} {x y : V}

theorem net_add (index : V → I) (hx : (x,true) ∉ H) (hy : (y,false) ∉ H) (i : I) :
    net index (add H x y) i = net index H i + unit (index x) i - unit (index y) i := by
  simp only [add,net,sum_insert (show (x,true) ∉ insert (y,false) H by simp [hx]),
    sum_insert hy, Bool.false_eq_true, ↓reduceIte]
  omega

/-- Conflicts can disappear as holds are added. Any remaining conflict
can be prescribed either way, provided balance is preserved. -/
structure Rules (index : V → I) (real : Holds V → Prop) (bad : Holds V → V → V → Prop) : Prop where
  empty : real ∅
  symm : ∀ {K x y}, bad K x y → bad K y x
  fresh : ∀ {K x y}, real K → Balanced index K → bad K x y → ∀ side, (x,side) ∉ K
  mono : ∀ {H K x y}, H ⊆ K → bad K x y → bad H x y
  extend : ∀ {K x y}, real K → Balanced index K → bad K x y →
    Balanced index (add K x y) → real (add K x y)

variable {real : Holds V → Prop} {bad : Holds V → V → V → Prop} (r : Rules index real bad)

/-- Only the net on remaining conflict ends matters. -/
private def Live (index : V → I) (bad : Holds V → V → V → Prop) (H : Holds V) :=
  ∃ a b, ∀ x y, bad H x y →
    net index H (index x) = unit a (index x) - unit b (index x)

include r

/-- Move an active surplus or deficit. If both have stopped occurring,
start at any remaining conflict. -/
theorem avoid [Fintype V] :
    ∃ H, real H ∧ Balanced index H ∧ ∀ x y, ¬ bad H x y := by
  classical
  have zero : Balanced index ∅ := by simp [Balanced,net]
  by_cases first : ∃ x y, bad ∅ x y
  swap
  · exact ⟨∅,r.empty,zero,by simpa using first⟩
  obtain ⟨w,_,_⟩ := first
  let options := univ.filter (fun H => real H ∧ Balanced index H ∧ Live index bad H)
  have start : ∅ ∈ options := mem_filter.mpr ⟨mem_univ _,r.empty,zero,
    index w,index w,by simp [net]⟩
  obtain ⟨H,h,best⟩ := exists_max_image options card ⟨∅,start⟩
  obtain ⟨ok,bal,a,b,eq⟩ := (mem_filter.mp h).2
  have step {x y : V} (edge : bad H x y) (u v : I)
      (next : ∀ s t, bad H s t → net index H (index s) + unit (index x) (index s) -
        unit (index y) (index s) = unit u (index s) - unit v (index s)) : False := by
    have out := r.fresh ok bal edge true
    have delta := net_add index out (r.fresh ok bal (r.symm edge) false)
    have roll (s t) (e : bad H s t) := (delta (index s)).trans (next s t e)
    have good (s t) (e : bad H s t) :
        -1 ≤ net index (add H x y) (index s) ∧ net index (add H x y) (index s) ≤ 1 := by
      rw [roll s t e]
      unfold unit
      split_ifs <;> omega
    have bound : Balanced index (add H x y) := by
      intro i
      by_cases ix : i = index x
      · exact ix.symm ▸ good x y edge
      by_cases iy : i = index y
      · exact iy.symm ▸ good y x (r.symm edge)
      rw [delta]
      simpa [unit,ix,iy] using bal i
    have sub : H ⊆ add H x y := fun _ m => mem_insert_of_mem (mem_insert_of_mem m)
    have more := card_lt_card (show H ⊂ add H x y from
      ⟨sub,fun back => out (back (mem_insert_self ..))⟩)
    exact more.not_ge (best _ (mem_filter.mpr ⟨mem_univ _,r.extend ok bal edge bound,
      bound,u,v,fun s t e => roll s t (r.mono sub e)⟩))
  refine ⟨H,ok,bal,?_⟩
  intro x y e
  by_cases active : ∃ s t, bad H s t ∧ (index s = a ∨ index s = b)
  · obtain ⟨s,t,f,h|h⟩ := active
    · apply step (r.symm f) (index t) b
      intro i j g
      rw [eq i j g,h]
      omega
    · apply step f a (index t)
      intro i j g
      rw [eq i j g,h]
      omega
  apply step e (index x) (index y)
  intro s t f
  have h : ¬ (index s = a ∨ index s = b) := fun z => active ⟨s,t,f,z⟩
  rw [eq s t f]
  simp [unit,(not_or.mp h).1,(not_or.mp h).2]

#print axioms avoid
end Holds
end ThreeEdges
