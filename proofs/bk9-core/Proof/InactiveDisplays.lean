import InactiveAgreement

/-! XII §§2–3. The active tips are all distinct and avoid every eight. -/
namespace BK9.V3.Inactive
open Finset SimpleGraph Static
variable {V : Type*} [DecidableEq V] {G H : SimpleGraph V} [DecidableRel G.Adj]
variable {S U X Q : Finset V} {P : Finset (Finset V)} {T : V → Finset V} {q a b v u : V}

variable {Y : V → V} {r : V}

structure Displays (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) (U : Finset V) (T : V → Finset V) (Y : V → V) :
    Prop extends Data G S P U T where
  tips : ∀ q ∈ U, LowTriangle G S (T q) (Y q) q

theorem Data.displays [Finite V] (m : Data G S P U T) :
    ∃ Y, Displays G S P U T Y := by
  classical
  have f (q : V) : ∃ y, q ∈ U → LowTriangle G S (T q) y q := by
    by_cases h : q ∈ U
    · obtain ⟨y,hy⟩ := m.display h
      exact ⟨y,fun _ => hy⟩
    exact ⟨q,fun k => (h k).elim⟩
  choose Y h using f
  exact ⟨Y,m,h⟩

namespace Displays
variable (m : Displays G S P U T Y)
include m

theorem dis_tri (hq : q ∈ U) (hr : r ∈ U) (ne : q ≠ r) : Disjoint (T q) (T r) :=
  (m.apart _ hq _ hr ne).mono (subset_insert ..) (subset_insert ..)

theorem no_three (hq : q ∈ U) (sub : Q ⊆ S) (dis : Disjoint Q (T q)) :
    degIn G Q (Y q) ≤ 2 := by
  have le := degIn_mono (G := G) (union_subset sub ((m.low _ hq).trans (filter_subset ..))) (Y q)
  rw [degIn_union dis] at le
  have hi : (T q).card ≤ degIn G (T q) (Y q) :=
    le_degIn_of_subset Subset.rfl (m.tips _ hq).first
  have := m.three _ hq
  have := m.cap _ (m.tips _ hq).hx
  omega

theorem inj : Set.InjOn Y ↑U := by
  intro q hq r hr eq
  by_contra ne
  have le := m.no_three hq ((m.low _ hr).trans (filter_subset ..)) (m.dis_tri hr hq (Ne.symm ne))
  rw [eq] at le
  have hi : (T r).card ≤ degIn G (T r) (Y r) :=
    le_degIn_of_subset Subset.rfl (m.tips _ hr).first
  have := m.three _ hr
  omega

theorem live (hq : q ∈ U) : Y q ∈ active G S U := by
  have t := m.tips _ hq
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨t.hx,?_⟩,?_⟩
  · classical
    exact (t.degrees m.critical (m.cap _ t.hx) (m.cap _ t.hy)).1
  intro k
  have le := m.no_three hq ((m.low _ k).trans (filter_subset ..)) (m.dis_tri k hq t.ne)
  have hi : (T (Y q)).card ≤ degIn G (T (Y q)) (Y q) :=
    le_degIn_of_subset Subset.rfl (fun _ => m.sees k)
  have := m.three _ k
  omega

theorem no_eight (hq : q ∈ U) (hp : Q ∈ P) (f : Q.card = 4) : Y q ∉ Q := by
  intro h
  have sub : T q ⊆ labels U T := fun _ k => mem_biUnion.mpr ⟨q,hq,mem_insert_of_mem k⟩
  have le := m.no_three hq (m.support _ hp) ((m.eight_off _ hp f).mono_right sub)
  have hi : (Q.erase (Y q)).card ≤ degIn G Q (Y q) := le_degIn_of_subset (erase_subset ..)
    (fun _ k => m.star _ hp _ h (m.live hq) _ (mem_erase.mp k).2 (mem_erase.mp k).1.symm)
  rw [card_erase_of_mem h,f] at hi
  omega

theorem positive (hq : q ∈ U) : 0 < cost G S P U T (Y q) := by
  obtain ⟨h,k⟩ := m.own (m.live hq)
  have := m.no_eight hq h
  have := m.size _ h
  rw [cost,ite_eq_left (m.live hq)]
  by_contra! no
  exact m.no_eight hq h (by omega) k

theorem only_tip (hq : q ∈ U) (hv : v ∈ T q) (ha : a ∈ active G S U) (e : G.Adj a v) :
    a = Y q := by
  have h := mem_anchors.mpr (show a ∈ S ∧ G.Adj v a from ⟨(mem_filter.mp (mem_sdiff.mp ha).1).1,e.symm⟩)
  rw [(m.tips _ hq).neighbors hv] at h
  exact (mem_insert.mp (mem_erase.mp h).2).resolve_right
    (fun k => m.active_off ha (mem_biUnion.mpr ⟨q,hq,k⟩))

end Displays
end BK9.V3.Inactive
