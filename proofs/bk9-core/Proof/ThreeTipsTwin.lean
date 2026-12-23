import ThreeTipsStarts

/-! A353 v2 VIII §4. The recorded completion in the shared-edge case. -/

namespace BK9.V3.Partition
open Finset Static Inactive Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D U Q R X : Finset V}
  {T : V → Finset V} {x y z u v a b i : V} {p q : Position V}

/-- Keep both opposite completions and the label that determines the B twin. -/
def EdgeTwin (G : SimpleGraph V) [DecidableRel G.Adj] (q : Position V) (x z : V) : Prop :=
  ∃ i R u, q.right i = some (R,z) ∧ Double G R (anchors G q.B x) x z u ∧ u ∉ R

omit [DecidableEq V] [Fintype V] in
theorem EdgeTwin.hit (e : EdgeTwin G q x z) : z ∈ anchors G q.B x := by
  obtain ⟨_,_,_,_,d,_⟩ := e
  exact d.wp

theorem EdgeTwin.twins (e : EdgeTwin G q x z) (m : Reverse.Minimum G) : Twins G x z := by
  obtain ⟨_,_,_,_,d,out⟩ := e
  exact d.twins m out

theorem EdgeTwin.isolated (e : EdgeTwin G q x z) (m : Reverse.Minimum G)
    (t : Tied G p q) (h : High G q.H x) : anchors G q.B x ∈ counted G q.B := by
  obtain ⟨_,_,_,_,d,_⟩ := e
  obtain ⟨J,W,w,hx,dJ,hi⟩ := h
  exact w.isolated (t.stable m).primary.flip t.filled.flip m hx hi d.sp d.diff

theorem EdgeTwin.contact (e : EdgeTwin G q x z) (m : Reverse.Minimum G)
    (t : Tied G p q) (h : High G q.H x) (own : v ∈ q.H) (adj : G.Adj v x)
    (miss : ¬ Completes G (anchors G q.B x) v) :
    PartialContact G q.B v z ∧ ∃ C ∈ counted G q.B, z ∈ C := by
  have g := (t.stable m).primary
  have ne : v ≠ z := fun eq => disjoint_right.mp g.disj own (eq.symm ▸ (mem_anchors.mp e.hit).1)
  have edge := ((e.twins m).2 v adj.ne ne).mp adj.symm
  have count := e.isolated m t h
  exact ⟨partial_counted count (Subset.refl _) (h.four m g.flip) e.hit edge.symm miss,
    _,count,e.hit⟩

/-- Two distinct highs cannot have the same recorded twin. If the other
high is outside the label it completes it. Inside it cannot save five. -/
theorem EdgeTwin.distinct (e : EdgeTwin G q x a) (f : EdgeTwin G q y b)
    (m : Reverse.Minimum G) (t : Tied G p q) (hx : High G q.H x)
    (hy : High G q.H y) (ne : x ≠ y) : a ≠ b := by
  rintro rfl
  obtain ⟨i,R,_,lab,d,_⟩ := e
  have g := t.stable m
  have c : Protected G q.flip i x R := ⟨t.filled.flip,hx,⟨a,lab⟩,d.xr⟩
  have out : y ∉ R := fun h => c.mate_no_save m g h ne.symm (hy.saves m g.primary.flip)
  have full : Completes G R y := fun u hu =>
    ((f.twins m).2 u (fun h => out (h ▸ hu)) (d.wr _ hu).ne.symm).mpr (d.wr _ hu)
  exact (f.twins m).1.ne (d.unique_left m full)

theorem WitnessGroups.nonstarter (s : WitnessGroups G J p q D W U T)
    (hx : x ∈ highs J W) (notU : ¬ UncountedPair G q x)
    (no : ¬ GroupStart G p q D x) : ∃ z, EdgeTwin G q x z := by
  have on : ¬ Off q.right x := fun off => no (s.off_start hx off)
  unfold Off at on
  push Not at on
  obtain ⟨i,R,z,lab,xr⟩ := on
  obtain ⟨hw,hi⟩ := mem_filter.mp hx
  have c : Protected G q.flip i x R := ⟨s.tied.filled.flip,s.high hx,⟨z,lab⟩,xr⟩
  have recd := s.stable.right.label _ _ _ lab
  have pair := c.paired s.min s.stable.flip.toGood recd.record
  cases c.classify s.min s.stable.flip.toGood recd.record with
  | transfer v d vr => exact (s.stable.flip.no_transfer s.min c d vr).elim
  | paired only one =>
    have count : CountedFour G q.B (anchors G q.B x) :=
      by_contra fun n => notU ⟨i,R,z,z,lab,xr,only,one,n⟩
    exact (no (.single one z ⟨s.tied,s.declared,
      ⟨J,W,s.witness,hw,_,.single hi.ge lab xr only one (.inl count)⟩,rfl⟩)).elim
  | two v d _ =>
    have one : Sole G (anchors G q.B x) x := ⟨pair.xp,fun _ hit => d.unique_left s.min hit⟩
    exact (no (.single one z ⟨s.tied,s.declared,
      ⟨J,W,s.witness,hw,_,.double hi.ge lab xr d⟩,rfl⟩)).elim
  | edge u d out _ => exact ⟨z,i,R,u,lab,d,out⟩

end BK9.V3.Partition
