import Partition.Install

/-! # A353 v2 V §2. The actual transfer, marking and protected exchange rules -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {R : Finset V} {i j x w s : V} {p q : Position V}

def Position.exchange (p : Position V) (x w : V) : Position V :=
  { p with
    B := insert w (p.B.erase x), H := (insert x p.H).erase w,
    left := revise p.left w x, right := revise p.right x w }

def Position.transfer (p : Position V) (i : V) (K : Book V) : Position V :=
  { p with left := Function.update p.left i none, right := K }

def Position.pair (p : Position V) (i j : V) (K : Book V) : Position V :=
  { p with right := K, marks := insert (i,j) p.marks }

theorem Protected.exchange_ready (a : Protected G p i x R) (m : Reverse.Minimum G)
    (h : Good G p) (wr : Completes G R w) : Ready G (p.exchange x w) := by
  have pair := a.paired m h wr
  have wb := (mem_anchors.mp pair.wp).1
  have fresh := disjoint_right.mp h.primary.disj wb
  have out := disjoint_left.mp h.primary.disj a.high.mem
  have filled : Filled (p.exchange x w).B (p.exchange x w).H := by
    intro v
    change v ∈ insert w (p.B.erase x) ∨ v ∈ (insert x p.H).erase w
    by_cases vw : v = w
    · exact .inl (mem_insert.mpr (.inl vw))
    by_cases vx : v = x
    · exact .inr (mem_erase.mpr ⟨vw,mem_insert.mpr (.inl vx)⟩)
    exact (a.fill v).imp (fun h => mem_insert_of_mem (mem_erase.mpr ⟨vx,h⟩))
      (fun h => mem_erase.mpr ⟨vw,mem_insert_of_mem h⟩)
  refine Filled.ready filled (a.swap m h wr).primary ?_ ?_
  · change Well G (insert w (p.B.erase x)) (revise p.left w x)
    rw [← erase_insert_of_ne (wr _ a.xr).ne]
    apply h.left.exchange m fresh
    obtain ⟨z,mem⟩ := a.labelled
    intro k Q u data xq
    have same : i = k := by
      by_contra diff
      exact disjoint_left.mp (h.left.apart _ _ _ _ _ _ mem data diff) a.xr xq
    subst k
    rw [mem] at data
    cases data
    exact wr
  apply h.right.exchange m out
  intro k Q u data wq
  have label := h.right.label _ _ _ data
  have key := h.primary.opp_coincide m.degree_le a.high.mem (a.high.saves m h.primary)
    label.sub label.four wq (wr _ a.xr).symm
  rw [key]
  exact pair.xp

/-- There is no exchange rule in the shared-edge alternative. -/
inductive Exchange (G : SimpleGraph V) [DecidableRel G.Adj] (p : Position V) :
    Position V → Prop where
  | transfer {i x w s : V} {R : Finset V} {j : V} {K : Book V}
      (a : Protected G p i x R) (d : Double G R (anchors G p.H x) x w s)
      (sr : s ∈ R) (reg : Install p.right (anchors G p.H x) x j K) :
      Exchange G p (p.transfer i K)
  | mark {i x w : V} {R : Finset V} {j : V} {K : Book V}
      (a : Protected G p i x R) (only : Sole G R w) (one : Sole G (anchors G p.H x) x)
      (reg : Install p.right (anchors G p.H x) x j K) :
      Exchange G p (p.pair i j K)
  | single {i x w : V} {R : Finset V} {j : V}
      (a : Protected G p i x R) (only : Sole G R w) (one : Sole G (anchors G p.H x) x)
      (label : ∃ z, p.right j = some (anchors G p.H x,z)) (marked : (i,j) ∈ p.marks) :
      Exchange G p (p.exchange x w)
  | double {i x w s : V} {R : Finset V}
      (a : Protected G p i x R) (d : Double G (anchors G p.H x) R w x s)
      (sp : s ∈ anchors G p.H x) : Exchange G p (p.exchange x w)

theorem Exchange.ready (step : Exchange G p q) (m : Reverse.Minimum G) (h : Ready G p) :
    Ready G q := by
  cases step with
  | transfer a d sr reg =>
    exact Filled.ready a.fill h.primary (h.left.remove _)
      (a.high.install m h.primary d.small h.right reg)
  | mark a only one reg =>
    exact Filled.ready a.fill h.primary h.left
      (a.high.install m h.primary (a.paired m h.toGood only.1).small h.right reg)
  | single a only _ _ _ => exact a.exchange_ready m h.toGood only.1
  | double a d _ => exact a.exchange_ready m h.toGood d.xp

theorem Protected.can_transfer (a : Protected G p i x R) (h : Good G p)
    (d : Double G R (anchors G p.H x) x w s) (sr : s ∈ R) :
    ∃ j K, Install p.right (anchors G p.H x) x j K ∧ Exchange G p (p.transfer i K) := by
  obtain ⟨j,K,reg⟩ := h.right.install (Q := anchors G p.H x)
    (disjoint_left.mp h.primary.disj a.high.mem)
  exact ⟨j,K,reg,.transfer a d sr reg⟩

theorem Protected.can_mark (a : Protected G p i x R) (h : Good G p)
    (only : Sole G R w) (one : Sole G (anchors G p.H x) x) :
    ∃ j K, Install p.right (anchors G p.H x) x j K ∧ Exchange G p (p.pair i j K) := by
  obtain ⟨j,K,reg⟩ := h.right.install (Q := anchors G p.H x)
    (disjoint_left.mp h.primary.disj a.high.mem)
  exact ⟨j,K,reg,.mark a only one reg⟩

theorem Protected.both_swaps (a : Protected G p i x R) (m : Reverse.Minimum G) (h : Good G p)
    (d : Double G (anchors G p.H x) R w x s) :
    Exchange G p (p.exchange x w) ∧ Exchange G p (p.exchange x s) := by
  have other : Double G (anchors G p.H x) R s x w :=
    ⟨(a.paired m h d.sp).flip m,d.xp,d.diff.symm⟩
  exact ⟨.double a d (a.opposite h d.sp), .double a other d.xr⟩

end BK9.V3.Partition
