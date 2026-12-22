import FamilyStep

/-! # Simultaneous reduction of any disjoint family of terminals (XV §1)

The ambient vertex type does not change. Each protected tip names its
contracted mark. The empty family is allowed.
-/

namespace BK9.V3
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G K : SimpleGraph V} [DecidableRel G.Adj]
    {S R Z : Finset V} {t : V → Finset V} {m : V → V}

structure MarkReduction (G : SimpleGraph V) [DecidableRel G.Adj] (S Z : Finset V)
    (t : V → Finset V) (m : V → V) (K : SimpleGraph V) [DecidableRel K.Adj] (R : Finset V) :
    Prop where
  family : TerminalFamily G S Z t m
  original : CriticalOn G S
  bound : ∀ v ∈ S, degIn G S v ≤ 5
  critical : CriticalOn K R
  cap : ∀ v ∈ R, degIn K R v ≤ 5
  split : LowSplitOn K R
  size : S.card = R.card + 4 * Z.card
  support : ∀ v, v ∈ R ↔ v ∈ S ∧ survives Z t m v
  lifts : EdgeLifts G S K R (markRep Z m)
  low : ∀ v ∈ Z, degIn K R v = 4
  unchanged : ∀ v ∈ R, v ∉ Z → degIn K R v = degIn G S v

namespace MarkReduction
variable [DecidableRel K.Adj] (p : MarkReduction G S Z t m K R)
include p

theorem sub : R ⊆ S := fun _ hv => ((p.support _).mp hv).1

theorem marks : Z ⊆ R := fun _ hz =>
  (p.support _).mpr ⟨(p.family.terminal _ hz).hx,p.family.stays hz⟩

theorem high_iff {v : V} :
    HighAt K R v ↔ v ∈ R ∧ v ∉ Z ∧ HighAt G S v := by
  constructor
  · rintro ⟨hv,dv⟩
    have out : v ∉ Z := fun hz => by have := p.low _ hz; omega
    exact ⟨hv,out,p.sub hv,(p.unchanged _ hv out).symm.trans dv⟩
  · rintro ⟨hv,out,_,dv⟩
    exact ⟨hv,(p.unchanged _ hv out).trans dv⟩

theorem unmarked {u v : V} (hu : u ∈ R) (hv : v ∈ R) (ou : u ∉ Z) (ov : v ∉ Z) :
    K.Adj u v ↔ G.Adj u v := by
  rw [p.lifts.edge _ hu _ hv]
  simp [markRep,ou,ov]

theorem orders : (5 ≤ S.card ∧ S.card % 4 = 1) ∧ (5 ≤ R.card ∧ R.card % 4 = 1) := by
  have := p.size
  have small := p.split.ore.order
  exact ⟨by omega,small⟩

theorem cases : (S.card = 5 ∨ S.card = 9 ∨ 13 ≤ S.card) ∧
    (R.card = 5 ∨ R.card = 9 ∨ 13 ≤ R.card) := by
  have := p.orders
  omega

end MarkReduction

theorem TerminalFamily.contract [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S Z : Finset V} (f : TerminalFamily G S Z t m)
    (h : CriticalOn G S) (ore : FiveOreOn G S)
    (cap : ∀ v ∈ S, degIn G S v ≤ 5) (cov : SquareCovered G S) :
    ∃ (K : SimpleGraph V) (_ : DecidableRel K.Adj) (R : Finset V), MarkReduction G S Z t m K R := by
  classical
  rcases Z.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · refine ⟨G,_,S,f,h,cap,h,cap,ore.low_split h cap cov,by simp,?_,?_,by simp,by simp⟩
    · simp [survives]
    · refine ⟨?_,?_,?_⟩
      · simp [markRep]
      · simp [markRep]
      · simp [markRep]
  · have d := f.terminal _ hx
    obtain ⟨K,dk,R,p⟩ := (f.next hx h).contract (d.critical h) (d.ore_reduce h ore)
      (d.cap h cap) (d.covered_reduce h cap cov)
    refine ⟨K,dk,R,f,h,cap,p.critical,p.cap,p.split,?_,?_,?_,?_,?_⟩
    · have sz := p.size
      rw [card_erase_of_mem hx] at sz
      have := d.size_reduction h
      have := card_pos.mpr (show Z.Nonempty from ⟨x,hx⟩)
      omega
    · exact fun v => (p.support v).trans (f.survivors_step hx v)
    · exact (d.edge_lifts h).compose p.lifts (fun v _ => f.rep_step hx v)
    · intro u hu
      by_cases eq : u = x
      · subst u
        have xr := (p.support x).mpr ((f.survivors_step hx x).mpr ⟨d.hx,f.stays hx⟩)
        exact (p.unchanged _ xr (notMem_erase x Z)).trans (d.degrees h (cap _ d.hx) (cap _ d.hy)).2.2.2.2.1
      · exact p.low _ (mem_erase.mpr ⟨eq,hu⟩)
    · intro u hu out
      have ne : u ≠ x := fun eq => out (eq.symm ▸ hx)
      have ur := (mem_insert.mp (p.sub hu)).resolve_left ne
      exact (p.unchanged _ hu (fun hm => out (mem_erase.mp hm).2)).trans
        ((d.reverse_join h).deg_split_interior ur).symm
termination_by Z.card
decreasing_by exact card_lt_card (erase_ssubset hx)

end BK9.V3
