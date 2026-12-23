import Partition.RestrictedSwap

/-! # A353 v2 VI §2. A nonspecial row can leave a nonexcluded label only as a hole -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {i j x y z w : V} {p q r : Position V} {R : Finset V}

structure Regular (G : SimpleGraph V) [DecidableRel G.Adj] (p : Position V) (i x : V) :
    Prop where
  mem : x ∈ actual G p i
  active : ¬ Excluded G p i
  ordinary : ¬ Special G p i x

theorem Regular.reached (a : Regular G p i x) (g : Stable G p)
    (up : ReflTransGen (Move G) p q) : Regular G q i x := by
  refine ⟨by rw [← g.actual_eq up]; exact a.mem,
    fun ex => a.active ((g.excluded_eq up).mpr ex),?_⟩
  rintro ⟨r,walk,data⟩
  exact a.ordinary ⟨r,up.trans walk,data⟩

theorem Regular.on_label (a : Regular G p i x) (m : Reverse.Minimum G)
    (g : Stable G p) (own : x ∈ p.B) : ∃ Q z, p.left i = some (Q,z) ∧ x ∈ Q := by
  obtain ⟨Q,z,mem⟩ := g.current_label m a.mem
  exact ⟨Q,z,mem,g.terminal.actual_occupant m g.toReady .refl mem a.mem own⟩

theorem Regular.protected_index (a : Regular G p i x) (m : Reverse.Minimum G)
    (g : Stable G p) (c : Protected G p j x R) : i = j := by
  obtain ⟨_,_,old,hit⟩ := a.on_label m g c.high.mem
  obtain ⟨_,lab⟩ := c.labelled
  exact (g.left.same old lab hit c.xr).1

theorem Regular.opposite_label (a : Regular G p.flip i w) (m : Reverse.Minimum G)
    (g : Stable G p) (c : Protected G p j x R) (hit : Completes G R w) :
    ∃ u, p.right i = some (anchors G p.H x,u) := by
  have wp := c.opposite g.toGood hit
  obtain ⟨P,u,lab,memb⟩ := a.on_label m g.flip (mem_anchors.mp wp).1
  have label := g.right.label _ _ _ lab
  have key := g.primary.opp_coincide m.degree_le c.high.mem (c.high.saves m g.primary)
    label.sub label.four memb (mem_anchors.mp wp).2
  exact ⟨u,key ▸ lab⟩

theorem Exchange.keeps_left (step : Exchange G p q) (m : Reverse.Minimum G)
    (g : Stable G p) (a : Regular G p i x) (own : x ∈ p.B) : x ∈ q.B := by
  cases step with
  | transfer | mark => exact own
  | @single j y w R k c only one lab marked =>
    by_cases same : x = y
    · subst y
      have eq := a.protected_index m g c
      subst j
      exact (a.active ⟨k,.inl marked⟩).elim
    exact mem_insert_of_mem (mem_erase.mpr ⟨same,own⟩)
  | @double j y w s R c d sp =>
    by_cases same : x = y
    · subst y
      have eq := a.protected_index m g c
      subst j
      have miss : ¬ ∃ k z, p.right k = some (anchors G p.H x,z) := by
        rintro ⟨k,z,lab⟩
        exact a.active ⟨k,.inr (.inl ⟨p,.refl,x,w,s,R,z,⟨c,d⟩,lab⟩)⟩
      exact (a.ordinary ⟨p,.refl,x,w,s,R,⟨c,d⟩,miss,by simp [c.xr]⟩).elim
    exact mem_insert_of_mem (mem_erase.mpr ⟨same,own⟩)

theorem Exchange.keeps_right (step : Exchange G p q) (m : Reverse.Minimum G)
    (g : Stable G p) (a : Regular G p.flip i x) (own : x ∈ p.H) : x ∈ q.H := by
  cases step with
  | transfer | mark => exact own
  | @single j y w R k c only one lab marked =>
    by_cases same : x = w
    · subst w
      obtain ⟨u,mem⟩ := a.opposite_label m g c only.1
      obtain ⟨v,old⟩ := lab
      have wp := c.opposite g.toGood only.1
      have eq := (g.right.same mem old wp wp).1
      subst k
      exact (a.active ⟨j,.inl ((p.marks_flip _).mpr marked)⟩).elim
    exact mem_erase.mpr ⟨same,mem_insert_of_mem own⟩
  | @double j y w s R c d sp =>
    by_cases same : x = w
    · subst w
      obtain ⟨u,mem⟩ := a.opposite_label m g c d.xp
      have seen : AtSix G p j i := ⟨p,.refl,y,x,s,R,u,⟨c,d⟩,mem⟩
      exact (a.active ⟨j,.inr (.inr (by simpa using seen))⟩).elim
    exact mem_erase.mpr ⟨same,mem_insert_of_mem own⟩

end BK9.V3.Partition
