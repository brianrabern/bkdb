import Partition.RepairSupport

/-! # A353 v2 VI §2. Score preservation for off-label changes -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {i x y : V} {p q r : Position V} {S T : Finset V} {R : Finset V}

/-- All occupants of unexcluded supports retain their status on this side. -/
def Preserves (G : SimpleGraph V) [DecidableRel G.Adj] (p : Position V) (S T : Finset V) : Prop :=
  ∀ i, ¬ Excluded G p i → ∀ v ∈ actual G p i, (v ∈ S ↔ v ∈ T)

theorem Preserves.cover (a : Preserves G p S T) : covered G p S = covered G p T := by
  ext j
  rw [mem_covered,mem_covered]
  apply and_congr_right
  intro sel
  exact exists_congr fun v => and_congr_right fun vf =>
    not_congr (a j sel.1 v (free_subset G p j vf))

theorem Preserves.designated (a : Preserves G p S T) :
    assigned G p \ S = assigned G p \ T := by
  ext v
  rw [mem_sdiff,mem_sdiff]
  apply and_congr_right
  intro d
  obtain ⟨j,h⟩ := mem_assigned.mp d
  exact not_congr (a j h.1 v h.2.1)

theorem Preserves.same (G : SimpleGraph V) [DecidableRel G.Adj] (p : Position V) (S : Finset V) :
    Preserves G p S S := fun _ _ _ _ => Iff.rfl

theorem Best.unchanged (b : Best G p q) (step : Move G q r)
    (left : Preserves G p q.B r.B) (right : Preserves G p.flip q.H r.H) : Best G p r := by
  apply b.move step left.cover.le right.cover.le
  rw [displacement,displacement,left.designated,right.designated]

theorem Best.erase (b : Best G p q) (m : Reverse.Minimum G)
    (own : y ∈ q.B) (off : Off q.left y) : Preserves G p q.B (q.B.erase y) := by
  intro i _ v hv
  have no := b.first.toStable.no_actual m b.path own off i
  rw [mem_erase]
  exact ⟨fun h => ⟨fun e => no (e ▸ hv),h⟩,fun h => h.2⟩

theorem preserves_insert (S : Finset V) (far : ∀ i, x ∉ actual G p i) :
    Preserves G p S (insert x S) := by
  intro i _ v hv
  exact ⟨fun h => mem_insert_of_mem h,fun h =>
    (mem_insert.mp h).resolve_left fun e => far i (e ▸ hv)⟩

theorem Ordinary.repair_off (a : Ordinary G q i x R) (m : Reverse.Minimum G)
    (b : Best G p q) (c : Repair G q.flip x y) : Off q.right y := by
  intro j Q z lab hit
  apply a.no_opposite m b j
  rw [b.first.toStable.flip.actual_eq (walk_flip b.path)]
  exact c.actual_mem m (b.stable m).flip.toGood lab hit

theorem Ordinary.repair_score (a : Ordinary G q i x R) (m : Reverse.Minimum G)
    (b : Best G p q) (c : Repair G q.flip x y) :
    Preserves G p.flip q.H ((insert x q.H).erase y) := by
  have add := preserves_insert q.H (a.no_opposite m b)
  have erase := b.flip.erase m c.old (a.repair_off m b c)
  intro j act v hv
  have eq : v ∈ q.H ↔ v ∈ insert x q.H := add j act v hv
  have eq' : v ∈ q.H ↔ v ∈ q.H.erase y := erase j act v hv
  rw [eq',mem_erase,mem_erase,eq]

end BK9.V3.Partition
