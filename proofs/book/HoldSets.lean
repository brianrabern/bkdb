import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Separating conflicts by maximal sets of holds

A hold prescribes a side for a vertex. No edge set is chosen.
Adding holds can only remove conflicts. A set is safe if all
remaining conflicts have neutral indices. We maximize twice, first among safe
sets and then allowing just one new surplus and one new deficit.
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

/-- An extension is allowed to have one new surplus and one new deficit,
both at previously neutral indices. They can cancel. -/
private def Layer (index : V → I) (H K : Holds V) :=
  ∃ a b, net index H a = 0 ∧ net index H b = 0 ∧
    ∀ i, net index K i = net index H i + unit a i - unit b i

omit [DecidableEq V] in
private theorem Layer.balanced (h : Layer index H K) (b : Balanced index H) :
    Balanced index K := by
  obtain ⟨a,c,ha,hc,eq⟩ := h
  intro i
  rw [eq]
  by_cases ia : i = a
  · subst i
    simp only [ha,unit]
    split_ifs <;> omega
  by_cases ic : i = c
  · subst i
    simp [hc,unit,ia]
  simpa [unit,ia,ic] using b i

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

private def Safe (index : V → I) (real : Holds V → Prop) (bad : Holds V → V → V → Prop)
    (H : Holds V) :=
  real H ∧ Balanced index H ∧
    ∀ x y, bad H x y → net index H (index x) = 0

include r
private theorem grow (h : Safe index real bad H)
    (k : real K) (bk : Balanced index K) (e : bad K x y)
    (l : Layer index H (add K x y)) :
    real (add K x y) ∧ K.card < (add K x y).card := by
  have fresh := r.fresh k bk e true
  exact ⟨r.extend k bk e (l.balanced h.2.1),
    card_lt_card ⟨fun _ m => mem_insert_of_mem (mem_insert_of_mem m),
      fun back => fresh (back (mem_insert_self ..))⟩⟩

/-- No matching, ordering of conflicts or decomposition into trails is required. -/
theorem avoid [Fintype V] :
    ∃ H, real H ∧ Balanced index H ∧ ∀ x y, ¬ bad H x y := by
  classical
  have init : Safe index real bad ∅ := ⟨r.empty,by simp [Balanced,net],by simp [net]⟩
  obtain ⟨H,hH,maxH⟩ := exists_max_image (univ.filter (Safe index real bad)) card
    ⟨∅,mem_filter.mpr ⟨mem_univ _,init⟩⟩
  have h := (mem_filter.mp hH).2
  refine ⟨H,h.1,h.2.1,?_⟩
  intro x y e
  have neutral := h.2.2
  have first : Layer index H (add H x y) :=
    ⟨_,_,neutral x y e,neutral y x (r.symm e),
      net_add index (r.fresh h.1 h.2.1 e true) (r.fresh h.1 h.2.1 (r.symm e) false)⟩
  obtain ⟨ok,more⟩ := grow r h h.1 h.2.1 e first
  let options := univ.filter fun K => H ⊆ K ∧ real K ∧ Layer index H K
  have mem : add H x y ∈ options := mem_filter.mpr ⟨mem_univ _,
    fun _ m => mem_insert_of_mem (mem_insert_of_mem m),ok,first⟩
  obtain ⟨M,m,best⟩ := exists_max_image options card ⟨_,mem⟩
  obtain ⟨sub,realM,layer⟩ := (mem_filter.mp m).2
  have bal := layer.balanced h.2.1
  have larger := more.trans_le (best _ mem)
  apply larger.not_ge
  apply maxH M
  refine mem_filter.mpr ⟨mem_univ _, realM,bal,?_⟩
  intro u v uv
  have nu := h.2.2 u v (r.mono sub uv)
  have nv := h.2.2 v u (r.mono sub (r.symm uv))
  obtain ⟨a,b,ha,hb,eq⟩ := layer
  have increase {w z : V} (edge : bad M w z) (l : Layer index H (add M w z)) : False := by
    obtain ⟨ok,lt⟩ := grow r h realM bal edge l
    exact lt.not_ge (best _ (mem_filter.mpr ⟨mem_univ _,
      fun _ i => mem_insert_of_mem (mem_insert_of_mem (sub i)),ok,l⟩))
  have newNet {w z : V} (edge : bad M w z) := net_add index
    (r.fresh realM bal edge true) (r.fresh realM bal (r.symm edge) false)
  by_cases ua : index u = a
  · apply (increase (r.symm uv) _).elim
    refine ⟨index v,b,nv,hb,?_⟩
    intro i
    rw [newNet (r.symm uv),eq,ua]
    omega
  by_cases ub : index u = b
  · apply (increase uv _).elim
    refine ⟨a,index v,ha,nv,?_⟩
    intro i
    rw [newNet uv,eq,ub]
    omega
  rw [eq,nu]
  simp [unit,ua,ub]

#print axioms avoid
end Holds
end ThreeEdges
