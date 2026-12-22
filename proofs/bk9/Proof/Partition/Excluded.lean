import Partition.EdgeRows

/-! # A353 v2 VI §1. Exclusions for the two labels covering a shared triangle -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {A K R P Q : Finset V} {i j k x w z u v : V}
  {p : Position V}

theorem Locked.no_hole (l : Locked G p i j A K) (h : Good G p)
    (mem : p.left i = some (R,z)) (hole : Hole p.B p.H x) : ¬ Completes G R x := by
  obtain ⟨P,u,lab,_⟩ := l.second
  exact fun hit => hole.2 ((h.right.label _ _ _ lab).sub (l.contact h mem hit lab))

/-- Any protected swap touching the opposite member of the pair starts
on its partner. This works for either of the two excluded configurations. -/
theorem Locked.only_partner (l : Locked G p i j A K) (m : Reverse.Minimum G)
    (h : Good G p) (lab : p.right j = some (P,u)) (c : Protected G p k x Q)
    (hit : Completes G Q w) (wp : w ∈ P) : k = i := by
  obtain ⟨R,z,old,_⟩ := l.first
  have other := h.right.label _ _ _ lab
  have equal := h.primary.opp_coincide m.degree_le c.high.mem (c.high.saves m h.primary)
    other.sub other.four wp (hit _ c.xr).symm
  have xp : Completes G P x := by rw [equal]; exact fun _ hv => (mem_anchors.mp hv).2
  have xr := l.flip.contact h.flip lab xp old
  obtain ⟨v,mem⟩ := c.labelled
  exact (h.left.same mem old c.xr xr).1

omit [Fintype V] [DecidableRel G.Adj] in
theorem Locked.label_sub (l : Locked G p i j A K) (mem : p.left i = some (R,z)) : R ⊆ A := by
  obtain ⟨Q,v,old,eq⟩ := l.first
  rw [mem] at old
  cases old
  exact (occupants R).trans eq.le

theorem Locked.second_completion (l : Locked G p i j A K) (h : Good G p)
    (t : Triangle G A K) (mem : p.left i = some (R,z)) (lab : p.right j = some (P,u))
    (x : V) : ∃ s ∈ R, s ≠ x ∧ Completes G P s := by
  have left := h.left.label _ _ _ mem
  have right := h.right.label _ _ _ lab
  have inc := l.label_sub mem
  have sub := l.flip.label_sub lab
  have lower := card_union_add_card_inter R K
  have bound := card_le_card (union_subset_union inc (Subset.refl K))
  rw [left.four.card_eq,t.six.card_eq] at lower
  rw [l.size] at bound
  obtain ⟨s,hit,out⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x} : Finset V).card < (R ∩ K).card by rw [card_singleton]; omega)
  obtain ⟨sr,sk⟩ := mem_inter.mp hit
  refine ⟨s,sr,fun e => out (mem_singleton.mpr e),?_⟩
  exact fun y hy => t.six.isClique sk (sub hy) (fun e =>
    disjoint_left.mp h.primary.disj (left.sub sr) (e.symm ▸ right.sub hy))

theorem Locked.wing_low (l : Locked G p i j A K) (m : Reverse.Minimum G)
    (g : Stable G p) (fill : Filled p.B p.H) (t : Triangle G A K)
    (mem : p.left i = some (R,z)) (xr : x ∈ R) : ¬ High G p.B x := by
  intro high
  obtain ⟨P,u,lab,_⟩ := l.second
  obtain ⟨s,sr,diff,sp⟩ := l.second_completion g.toGood t mem lab x
  have eq := l.opposite m g.toGood high xr mem lab
  rw [eq] at sp
  have c : Protected G p i x R := ⟨fill,high,⟨z,mem⟩,xr⟩
  have pair := c.paired m g.toGood (g.left.label _ _ _ mem).record
  exact g.no_transfer m c ⟨pair,sp,diff⟩ sr

theorem Locked.six_high (l : Locked G p i j K A) (m : Reverse.Minimum G)
    (h : Good G p) (t : Triangle G A K) (mem : p.left i = some (R,z))
    (lab : p.right j = some (P,u)) (xr : x ∈ R) (high : High G p.B x) :
    x = u ∧ x ∈ A ∩ K := by
  obtain ⟨T,w,old,eq⟩ := l.second
  rw [lab] at old
  cases old
  have sole := (h.right.label _ _ _ lab).sole_of_five eq t.five.card_eq
  have opp := l.opposite m h high xr mem lab
  have xp : Completes G P x := by rw [opp]; exact fun _ hv => (mem_anchors.mp hv).2
  have xa : x ∈ A := eq.le (show x ∈ support G P from Or.inr xp)
  exact ⟨sole.2 _ xp,mem_inter.mpr ⟨xa,l.label_sub mem xr⟩⟩

end BK9.V3.Partition
