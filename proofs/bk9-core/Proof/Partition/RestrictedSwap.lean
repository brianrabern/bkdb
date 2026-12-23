import Partition.RestrictedMoves

/-! # A353 v2 VI §1. Both scores under every permitted protected swap -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {i j x w s z : V} {p q : Position V} {R : Finset V}

theorem Stable.excluded_exchange (g : Stable G p) (m : Reverse.Minimum G)
    (ex : Excluded G p i) (vx : x ∈ actual G p i) (vw : w ∈ actual G p i)
    (S : Finset V) : Preserves G p S ((insert x S).erase w) := by
  intro j free v hv
  have ne : i ≠ j := fun e => free (e ▸ ex)
  have out := disjoint_right.mp (g.terminal.actual_apart m g.toReady ne) hv
  have ax : v ≠ x := fun e => out (e.symm ▸ vx)
  have aw : v ≠ w := fun e => out (e.symm ▸ vw)
  simp [ax,aw]

theorem Best.paired_exchange (b : Best G p q) (m : Reverse.Minimum G)
    (c : Protected G q i x R) (hit : Completes G R w)
    (old : q.right j = some (anchors G q.H x,z))
    (left : Excluded G q i) (right : Excluded G q.flip j)
    (step : Move G q (q.exchange x w)) : Restricted G p q (q.exchange x w) := by
  have g := b.stable m
  have pair := c.paired m g.toGood hit
  obtain ⟨_,lab⟩ := c.labelled
  have ex := (b.first.toStable.excluded_eq b.path).mpr left
  have ex' := (b.flip.first.toStable.excluded_eq b.flip.path).mpr right
  have va : w ∈ actual G p i := by
    rw [b.first.toStable.actual_eq b.path]
    exact c.appears hit step
  have new : (q.exchange x w).right j =
      some ((insert x (anchors G q.H x)).erase w,w) := by
    simp [Position.exchange,revise,old,pair.wp]
  have vb : x ∈ actual G p.flip j := actual_in (walk_flip (b.path.tail step)) new
    (mem_erase.mpr ⟨(hit _ c.xr).ne.symm,mem_insert_self _ _⟩)
  refine ⟨step,b,b.unchanged step ?_ ?_⟩
  · change Preserves G p q.B (insert w (q.B.erase x))
    rw [← erase_insert_of_ne (hit _ c.xr).ne]
    exact b.first.toStable.excluded_exchange m ex va (actual_in b.path lab c.xr) _
  exact b.flip.first.toStable.excluded_exchange m ex' vb (actual_in b.flip.path old pair.wp) _

theorem Best.marked_exchange (b : Best G p q) (m : Reverse.Minimum G)
    (c : Protected G q i x R) (only : Sole G R w) (one : Sole G (anchors G q.H x) x)
    (old : q.right j = some (anchors G q.H x,z)) (mark : (i,j) ∈ q.marks) :
    Restricted G p q (q.exchange x w) :=
  b.paired_exchange m c only.1 old ⟨j,.inl mark⟩
    ⟨i,.inl ((q.marks_flip _).mpr mark)⟩
    (.inr (.inl (.inl (.single c only one ⟨z,old⟩ mark))))

theorem CaseTwo.restricted (c : CaseTwo G q i x w s R) (m : Reverse.Minimum G)
    (b : Best G p q) : Restricted G p q (q.exchange x w) := by
  have g := b.stable m
  have hit := c.double.xp
  have pair := c.active.paired m g.toGood hit
  have step := (c.moves m g.toGood).1
  by_cases labelled : ∃ j z, q.right j = some (anchors G q.H x,z)
  · obtain ⟨j,z,old⟩ := labelled
    have seen : AtSix G q i j := ⟨q,.refl,x,w,s,R,z,c,old⟩
    exact b.paired_exchange m c.active hit old ⟨j,.inr (.inl seen)⟩
      ⟨i,.inr (.inr (by simpa using seen))⟩ step
  have active : ¬ Excluded G p i := by
    intro ex
    obtain ⟨j,A,K,l⟩ := ((b.first.toStable.excluded_eq b.path).mp ex).locked m g
    obtain ⟨P,z,old,_⟩ := l.second
    obtain ⟨_,lab⟩ := c.active.labelled
    have key := l.opposite m g.toGood c.active.high c.active.xr lab old
    exact labelled ⟨j,z,key ▸ old⟩
  let T := insert x (anchors G q.H x) ∩ insert s (insert w R)
  have tx : x ∈ T := by simp [T,c.active.xr]
  have tw : w ∈ T := by simp [T,pair.wp]
  have special (v : V) (hv : v ∈ T) : Special G p i v :=
    ⟨q,b.path,x,w,s,R,c,labelled,hv⟩
  have inF (v : V) (hv : v ∈ T) := (special v hv).free m b.first.toStable
  have yes (v : V) (hv : v ∈ T) : v ∈ assigned G p := mem_assigned.mpr
    ⟨i,active,free_subset G p i (inF _ hv),.inr (.inl (special v hv))⟩
  have right : Preserves G p.flip q.H (q.exchange x w).H := by
    intro j _ v hv
    have no := fun (u : V) (hu : u ∈ T) => (mem_freeRows.mp (inF _ hu)).2.2.1 j
    have vx : v ≠ x := fun e => no x tx (e ▸ hv)
    have vw : v ≠ w := fun e => no w tw (e ▸ hv)
    simp [Position.exchange,vx,vw]
  have left : (q.exchange x w).B = (insert w q.B).erase x :=
    (erase_insert_of_ne (hit _ c.active.xr).ne).symm
  refine ⟨step,b,b.move step ?_ right.cover.le ?_⟩
  · rw [left]
    exact b.first.toStable.release_coverage m (free_subset G p i (inF _ tw))
      (fun _ => inF _ tx) _
  have fresh := disjoint_right.mp g.primary.disj (mem_anchors.mp pair.wp).1
  rw [displacement,displacement,left,right.designated,
    equal_displacement fresh c.active.high.mem (yes _ tw) (yes _ tx)]

end BK9.V3.Partition
