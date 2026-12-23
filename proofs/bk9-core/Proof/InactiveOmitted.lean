import InactiveCore
import OmittedColour

/-! XII §3. A missing large mate edge consumes the whole budget before identification. -/
namespace BK9.V3.Inactive
open Finset SimpleGraph Static
variable {V : Type*} [DecidableEq V] {G H : SimpleGraph V} [DecidableRel G.Adj]
variable {S U X Q : Finset V} {P : Finset (Finset V)} {T : V → Finset V} {q a b v u : V}

theorem Data.empty_core (m : Data G S P U T) (n : ¬FiveOreOn G S) (empty : U = ∅) :
    StaticCore G S P := by
  subst U
  have eq : active G S ∅ = highs G S := by simp [active]
  have c := m.contains
  have f := m.cover
  have g := m.star
  have s := m.separate
  rw [eq] at c f g s
  refine ⟨m.critical,n,m.cap,m.support,m.size,m.disjoint,c,f,g,s,?_⟩
  intro v hv
  rw [receipts,← eq]
  exact m.low_cap _ hv

namespace Displays
variable [Finite V] {Y : V → V} (m : Displays G S P U T Y)
include m

theorem no_omission (n : ¬FiveOreOn G S) (h : Q ∈ P)
    (ha : a ∈ Q) (hb : b ∈ Q) (ne : a ≠ b) (no : ¬G.Adj a b)
    (oa : a ∉ labels U T) (ob : b ∉ labels U T)
    (za : incoming G S P U a = 0) (zb : incoming G S P U b = 0) : False := by
  have ca := m.end_cost h ha hb ne no oa za
  have cb := m.end_cost h hb ha ne.symm (fun e => no e.symm) ob zb
  have all (v) (va : v ∈ active G S U) : cost G S P U T v = 0 := by
    have vs := (mem_filter.mp (mem_sdiff.mp va).1).1
    have ab : v ∉ ({a,b} : Finset V) := by
      simp only [mem_insert,mem_singleton,not_or]
      exact ⟨fun e => no (m.star _ h _ ha (e ▸ va) _ hb ne),
        fun e => no (m.star _ h _ hb (e ▸ va) _ ha ne.symm).symm⟩
    have sub : insert v ({a,b} : Finset V) ⊆ S := insert_subset vs
      (insert_subset (m.support _ h ha) (singleton_subset_iff.mpr (m.support _ h hb)))
    have le := sum_le_sum_of_subset (f := cost G S P U T) sub
    rw [sum_insert ab,sum_pair ne,ca,cb] at le
    have := m.critical.non_ore_bound n
    have t := m.total_charge
    unfold total at t
    omega
  have empty : U = ∅ := by
    apply eq_empty_of_forall_notMem
    intro q hq
    exact (m.positive hq).ne' (all _ (m.live hq))
  obtain ⟨x,xq,xa⟩ := m.contains _ h
  have f : Q.card = 4 := by
    have z := all _ xa
    rw [cost,ite_eq_left xa,m.group_eq h xq] at z
    have := m.size _ h
    omega
  apply Omitted.impossible (G := G) (S := S) (P := P) (X := Q) (x := a) (y := b)
  refine ⟨m.empty_core n empty,m.single,?_,mem_filter.mpr ⟨h,f⟩,ha,hb,ne,no⟩
  intro R hr fr u hu v hv diff miss
  simpa only [incoming,active,empty,sdiff_empty,receipts] using m.zero R hr fr u hu v hv diff miss

theorem eight_complete (n : ¬FiveOreOn G S) (h : Q ∈ P) (f : Q.card = 4) : CliqueOn G Q := by
  intro a ha b hb ne
  by_contra no
  have off := disjoint_left.mp (m.eight_off _ h f)
  exact m.no_omission n h ha hb ne no (off ha) (off hb)
    (m.zero _ h f _ ha _ hb ne no) (m.zero _ h f _ hb _ ha ne.symm (fun e => no e.symm))

end Displays
end BK9.V3.Inactive
