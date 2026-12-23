import Partition.PartialContact

/-! # A353 v2 VI §4. The transfer test for a witness vertex -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] {x y z : V} {p q : Position V} {B H W : Finset V}

theorem Tied.compare (t : Tied G p q) (m : Reverse.Minimum G)
    (next : Valid G B H) (fill : Filled B H) (costBound : cost G B + cost G H ≤
      cost G q.B + cost G q.H) (left : Keeps q.left B) (right : Keeps q.right H) :
    componentCount G q ≤ (counted G B).card + (counted G H).card := by
  have primary : Primary G B H := by
    apply (t.stable m).primary.move next
    unfold total
    rw [t.filled.empty,fill.empty,card_empty]
    omega
  have step := t.toBest.filled_compare m t.filled fill primary left right
  exact t.least _ (.single step) fill

theorem Tied.cost_le (t : Tied G p q) (m : Reverse.Minimum G)
    (next : Valid G B H) (fill : Filled B H) :
    cost G q.B + cost G q.H ≤ cost G B + cost G H := by
  have bound := (t.stable m).primary.optimal B H next
  unfold total at bound
  rw [t.filled.empty,fill.empty,card_empty] at bound
  omega

/-- At equality in the primary objective, the only possibility would be
four H contacts and five B contacts. The drop in the number of counted
components then violates the first tie. -/
theorem Tied.transfer_loss (t : Tied G p q) (m : Reverse.Minimum G)
    (own : x ∈ q.H) (lower : 4 ≤ degIn G q.H x)
    (gain : cost G (q.H.erase x) + 4 ≤ cost G q.H)
    (eligible : Off q.right x ∨ 5 ≤ degIn G q.H x)
    (free : Free G (insert x q.B)) (loss : (counted G (insert x q.B)).card <
      (counted G q.B).card) : False := by
  have g := t.stable m
  have fresh := disjoint_right.mp g.primary.disj own
  have next : Valid G (insert x q.B) (q.H.erase x) :=
    ⟨disjoint_insert_left.mpr ⟨notMem_erase _ _,g.primary.disj.mono_right (erase_subset _ _)⟩,
      free,g.primary.right.mono (erase_subset _ _)⟩
  have fill : Filled (insert x q.B) (q.H.erase x) := by
    intro v
    by_cases same : v = x
    · exact .inl (mem_insert.mpr (.inl same))
    exact (t.filled v).imp (fun h => mem_insert_of_mem h) (fun h => mem_erase.mpr ⟨same,h⟩)
  have low := t.cost_le m next fill
  have deg := (degIn_le_degree (G := G) (q.B ∪ q.H) x).trans (m.degree_le _)
  rw [degIn_union g.primary.disj] at deg
  have edge : cost G (insert x q.B) + (counted G q.B).card =
      cost G q.B + degIn G q.B x + (counted G (insert x q.B)).card := by
    unfold cost
    rw [edges_insert fresh]
    omega
  have degreeH : degIn G q.H x = 4 := by omega
  have off := eligible.resolve_right (by omega)
  have cmp := t.compare m next fill (by omega)
    (fun _ _ _ lab => (g.left.label _ _ _ lab).sub.trans (subset_insert _ _))
    (fun _ _ _ lab => ((g.right.erase off).label _ _ _ lab).sub)
  unfold componentCount at cmp
  unfold cost at gain
  rw [edges_erase own] at gain
  omega

variable [DecidableRel J.Adj]

theorem Witness.transfer (w : Witness G q.H J W) (m : Reverse.Minimum G) (t : Tied G p q)
    (hx : x ∈ W) (eligible : Off q.right x ∨ 5 ≤ degIn G q.H x)
    (a : PartialContact G q.B x y) (b : PartialContact G q.B x z)
    (diff : y ≠ z) (count : ∃ U ∈ counted G q.B, y ∈ U) : False := by
  have h := (t.stable m).primary
  have lower := w.lower hx
  have gain := w.gain h.flip (m.degree_le _) hx
  have deg := (degIn_le_degree (G := G) (q.B ∪ q.H) x).trans (m.degree_le _)
  rw [degIn_union h.disj] at deg
  have upper := degIn_mono (G := G) w.sub x
  exact t.transfer_loss m (w.sub hx) (by omega) (by omega) eligible
    (a.free b diff h.left (by omega))
    (a.loss b diff (disjoint_right.mp h.disj (w.sub hx)) count)

end BK9.V3.Partition
