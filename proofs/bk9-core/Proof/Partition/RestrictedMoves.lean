import Partition.Restricted

/-! # A353 v2 VI §2. Restricted single releases, large exchanges and filled comparisons -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {i x y : V} {p q r : Position V} {R B H S : Finset V}

omit [Fintype V] in
theorem equal_displacement (out : x ∉ B) (old : y ∈ B) (xd : x ∈ S) (yd : y ∈ S) :
    (S \ (insert x B).erase y).card = (S \ B).card := by
  have ne : x ≠ y := fun e => out (e.symm ▸ old)
  have eq : S \ (insert x B).erase y = insert y ((S \ B).erase x) := by
    ext v
    simp only [mem_sdiff,mem_insert,mem_erase]
    grind
  rw [eq,card_insert_of_notMem (by simp [old]),card_erase_add_one
    (mem_sdiff.mpr ⟨xd,out⟩)]

theorem Ordinary.restricted (a : Ordinary G q i x R) (m : Reverse.Minimum G)
    (b : Best G p q) (yr : y ∈ R) (yd : y ∈ assigned G p)
    (ok : Permitted G (insert x R) y)
    (keep : covered G p q.B ⊆ covered G p ((insert x q.B).erase y)) :
    ∃ r, Restricted G p q r ∧ r.B = (insert x q.B).erase y ∧ r.H = q.H ∧
      r.left i = some ((insert x R).erase y,y) := by
  have g := b.stable m
  obtain ⟨r,step,left,right,lab⟩ := a.release m g.toGood yr ok
  have xd := mem_assigned.mpr ⟨i,a.designated m b⟩
  have eq := equal_displacement a.hole.1 ((a.record g.toGood).sub yr) xd yd
  refine ⟨r,⟨step,b,b.move step ?_ ?_ ?_⟩,left,right,lab⟩
  · rwa [left]
  · rw [right]
  rw [displacement,displacement,left,right,eq]

theorem Best.large_exchange (b : Best G p q) (m : Reverse.Minimum G)
    (own : x ∈ q.B) (large : Large G x) (eq : cost G q.B = cost G (q.B.erase x) + 5)
    (hit : y ∈ anchors G q.H x) :
    ∃ r, Restricted G p q r ∧ r.B = insert y (q.B.erase x) ∧ r.H = (insert x q.H).erase y := by
  have g := b.stable m
  have ly := (g.primary.large_swap m own large eq hit).2.2.2.2
  obtain ⟨r,step,left,right,_⟩ := (Local.large x y own large eq hit).realize m g.toGood
  refine ⟨r,⟨step,b,b.unchanged step ?_ ?_⟩,left,right⟩
  · rw [left]
    intro i _ v hv
    have small := actual_small m b.first.toReady hv
    have vx : v ≠ x := fun e => small (e.symm ▸ large)
    have vy : v ≠ y := fun e => small (e.symm ▸ ly)
    change v ∈ q.B ↔ v ∈ insert y (q.B.erase x)
    simp [vx,vy]
  rw [right]
  intro i _ v hv
  have small := actual_small m b.flip.first.toReady hv
  have vx : v ≠ x := fun e => small (e.symm ▸ large)
  have vy : v ≠ y := fun e => small (e.symm ▸ ly)
  change v ∈ q.H ↔ v ∈ (insert x q.H).erase y
  simp [vx,vy]

theorem Stable.same_book (g : Stable G p) (m : Reverse.Minimum G)
    (up : ReflTransGen (Move G) p q) (next : ReflTransGen (Move G) p r)
    (eq : q.left = r.left) : Preserves G p q.B r.B := by
  intro i _ v hv
  obtain ⟨Q,z,old⟩ := g.current_label m hv
  obtain ⟨R,w,mem,_⟩ := g.terminal.between m g.toReady .refl up _ _ _ old
  have lab := eq ▸ mem
  exact ⟨fun hit => ((g.reached m next).left.label _ _ _ lab).sub
    (g.terminal.actual_occupant m g.toReady up mem hv hit),
    fun hit => ((g.reached m up).left.label _ _ _ mem).sub
    (g.terminal.actual_occupant m g.toReady next lab hv hit)⟩

theorem Best.filled_compare (b : Best G p q) (m : Reverse.Minimum G)
    (fill : Filled q.B q.H) (after : Filled B H) (primary : Primary G B H)
    (left : Keeps q.left B) (right : Keeps q.right H) :
    Restricted G p q {q with B := B,H := H} := by
  have step : Move G q {q with B := B,H := H} :=
    .inr (.inl (.inr (.inl (.compare B H fill after primary left right))))
  have next := b.path.tail step
  exact ⟨step,b,b.unchanged step (b.first.toStable.same_book m b.path next rfl)
    (b.first.toStable.flip.same_book m (walk_flip b.path) (walk_flip next) rfl)⟩

end BK9.V3.Partition
