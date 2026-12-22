import LiftedPairs
import ProtectedReduction

/-! # The order of a low-split graph with clustered highs, XV §4

The argument allows a vacuous family and works independently of the
slot reservations. It does not rule out the two largest orders.
-/

namespace BK9.V3
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G K : SimpleGraph V}
    [DecidableRel G.Adj] {S R Z : Finset V} {t : V → Finset V} {m : V → V}

theorem MarkReduction.base_of_terminal_cover [DecidableRel K.Adj]
    (p : MarkReduction G S Z t m K R)
    (cover : ∀ u, HighAt G S u → ∃ z ∈ Z, markRep Z m z u) :
    R.card = 5 ∧ CliqueOn K R := by
  have none : ∀ u, ¬HighAt K R u := by
    intro u hu
    obtain ⟨hr,no,orig⟩ := p.high_iff.mp hu
    obtain ⟨z,hz,rfl | ⟨_,eq⟩⟩ := cover _ orig
    · exact no hz
    · exact (((p.support _).mp hr).2 z hz).1 eq
  have size : R.card = 5 := by
    by_contra ne
    obtain ⟨u,hu⟩ := card_pos.mp (lt_of_lt_of_le (by decide) p.orders.2.1)
    have lt : degIn K R u ≠ 5 := fun h => none u ⟨hu,h⟩
    have low := p.critical.min_degree hu
    have cap := p.cap u hu
    obtain ⟨v,hv,_⟩ := p.split.low_sees_high ne u (mem_filter.mpr ⟨hu,by omega⟩)
    exact none v hv
  refine ⟨size,?_⟩
  intro u hu v hv uv
  have eq : anchors K R u = R.erase u := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨m,e⟩ := mem_anchors.mp ha
      exact mem_erase.mpr ⟨e.ne.symm,m⟩
    · rw [card_erase_of_mem hu,size]
      exact p.critical.min_degree hu
  exact (mem_anchors.mp (show v ∈ anchors K R u by rw [eq]; exact mem_erase.mpr ⟨uv.symm,hv⟩)).2

variable [Finite V]

theorem AllTerminal.base (atc : AllTerminal G S) (l : LowSplitOn G S)
    (h : CriticalOn G S) (cap : ∀ v ∈ S, degIn G S v ≤ 5) (c : HighClusters G S) :
    ∃ (Z : Finset V) (t : V → Finset V) (m : V → V)
      (K : SimpleGraph V) (_ : DecidableRel K.Adj) (R : Finset V),
      MarkReduction G S Z t m K R ∧ R.card = 5 ∧ CliqueOn K R ∧ Z.card ≤ 3 ∧
      ∀ u, HighAt G S u → ∃ z ∈ Z, markRep Z m z u := by
  obtain ⟨Z,t,m,f,cov⟩ := atc
  obtain ⟨K,inst,R,p⟩ := f.contract h l.ore cap c.covered
  obtain ⟨size,cl⟩ := p.base_of_terminal_cover cov
  exact ⟨Z,t,m,K,inst,R,p,size,cl,p.three_marks c cl,cov⟩

theorem LowSplitOn.order_bound (l : LowSplitOn G S) (h : CriticalOn G S)
    (cap : ∀ v ∈ S, degIn G S v ≤ 5) (c : HighClusters G S) : S.card ≤ 17 := by
  rcases l.all_or_blocked c with tc | ⟨eq,_⟩
  · obtain ⟨Z,t,m,K,inst,R,p,size,_,bound,_⟩ := tc.base l h cap c
    have := p.size
    omega
  · omega

theorem ProtectedReduction.order_bound [DecidableRel K.Adj] {P : Finset (Finset V)}
    (p : ProtectedReduction G S P t m K R) :
    R.card = 5 ∨ R.card = 9 ∨ R.card = 13 ∨ R.card = 17 := by
  have := p.split.order_bound p.critical p.cap (fun _ _ _ => p.high_cliques)
  have := p.orders.2
  omega

end BK9.V3
