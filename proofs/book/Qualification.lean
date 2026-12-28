import Reserved
import PairedRow

/-! # One triangle bounds all shared contacts -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

variable {U : Finset V}

/-- The same argument reads either kind of domain at any position. -/
theorem Domain.support (a : P.Domain G r K b D U s) (sel : P.Selected G r K)
    (m : Reverse.Minimum G) (xu : x ∈ U) :
    x ∈ D ∧ (∀ v ∈ D, v ≠ x → G.Adj x v) ∧
      (x ∈ s b → D = carrier G (anchors G (s (!b)) x)) := by
  have ref : P.has G r (!b) D ∧ x ∈ D := by
    rcases a.roster with ⟨_,n⟩ | ⟨_,_,h,all⟩
    · exact name_spec (n x xu)
    exact ⟨h,(all _ xu).2.2⟩
  have cs := a.cur.1.1
  obtain ⟨f,id⟩ := (With.transfer ⟨sel.best.1,rfl⟩ cs ref.1).occupants (cs.1 b).1.right
  have eq (xs : x ∈ s b) : D = carrier G (anchors G (s (!b)) x) := by
    rw [← (a.release _ xu xs).identify m cs.1 f (id.ge ref.2),id]
  refine ⟨ref.2,?_,eq⟩
  rcases (cs.1 b).2 x with xs | xs
  · rw [eq xs]
    exact release_sees m sel cs (a.release _ xu xs)
  exact fun _ h => f.sees (mem_inter.mpr ⟨ref.2,xs⟩) (id.ge h)

structure Ready (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) (s : Sides V) (b : Bool) (R D T : Finset V) : Prop where
  domain : P.Domain G r K b D (R ∪ T) s
  here : R ⊆ s b
  away : T ⊆ s (!b)
  size : T.card + 1 = R.card

/-- All exterior witness contacts seen by a replacement share one
universal triangle. For a pair use its unique replacement as the third vertex. -/
theorem Ready.qualifies (rd : P.Ready G r K s b R D T)
    (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (j : Witness G (s b) J W) (high : HighAt J W x) (hx : x ∈ R) (many : 1 < R.card) :
    ∃ v ∈ fixed G s b, ∃ w ∈ fixed G s b, v ≠ w ∧ G.Adj x v ∧ G.Adj x w ∧
      v ∉ D ∧ w ∉ D ∧ degIn G (R ∪ T) v ≤ R.card ∧ degIn G (R ∪ T) w ≤ R.card := by
  classical
  let U := R ∪ T
  have a := rd.domain
  have xu := mem_union_left T hx
  have xs := rd.here hx
  let A := anchors G (s b) x
  let Q := anchors G (s (!b)) x
  have c := a.cur.1.1.1
  have rx := a.release _ xu xs
  have q := rx.face m c
  have support := a.support sel m xu
  have eq : D = carrier G Q := support.2.2 xs
  have five : A.card = 5 := ((c b).1.opposite (m.degree_le _) xs rx.2).1
  have dis : Disjoint (A ∩ D) (insert x Q) := by
    apply Finset.disjoint_left.mpr
    intro v h k
    obtain ⟨vs,e⟩ := mem_anchors.mp (mem_inter.mp h).1
    exact Finset.disjoint_left.mp (c b).1.disj vs (q.sub ((mem_insert.mp k).resolve_left e.ne.symm))
  have le := card_le_card (union_subset (inter_subset_right (s₁ := A))
    (insert_subset support.1 ((contained G Q).trans eq.ge)))
  rw [card_union_of_disjoint dis,card_insert_of_notMem
    (show x ∉ Q from fun h => (mem_anchors.mp h).2.ne rfl),q.four.card_eq] at le
  let B := (A \ D).filter fun z => ∃ w ∈ T, G.Adj w z
  have bd : Disjoint D B := Finset.disjoint_left.mpr fun _ h k =>
    (mem_sdiff.mp (mem_filter.mp k).1).2 h
  have common (z) (k : z ∈ B) (v) (hv : v ∈ R) : G.Adj v z := by
    obtain ⟨inA,w,hw,e⟩ := mem_filter.mp k
    have sat := (j.saturated (c b).1 (m.degree_le _) high.1 high.2.ge).2.2.1
    have zw := (mem_anchors.mp (sat.ge (mem_sdiff.mp inA).1)).1
    have h := mem_union_left T hv
    have ne : z ≠ v := fun eq => (mem_sdiff.mp inA).2 (eq.symm ▸ (a.support sel m h).1)
    exact (a.trial m sel h (rd.here hv) (mem_union_right _ hw) (rd.away hw)).sees m sel j zw ne e
  have bound : D.card + B.card ≤ 8 := by
    rw [← card_union_of_disjoint bd]
    suffices ∃ F ⊆ U, 3 ≤ F.card ∧ ∀ z ∈ B, ∀ v ∈ F, G.Adj v z by
      obtain ⟨F,sub,size,all⟩ := this
      apply BK9.F.Parts.small m (sub.trans (show U ⊆ D from
        fun _ h => (a.support sel m h).1) |>.trans subset_union_left) size
      intro v h z k ne
      exact (mem_union.mp k).elim (fun d => (a.support sel m (sub h)).2.1 z d ne)
        (fun d => all z d v h)
    by_cases big : 3 ≤ R.card
    · exact ⟨R,subset_union_left,big,common⟩
    have size := rd.size
    refine ⟨U,Subset.rfl,?_,?_⟩
    · rw [show U = R ∪ T from rfl,card_union_of_disjoint ((c b).1.disj.mono rd.here rd.away)]
      omega
    intro z k v hv
    rcases mem_union.mp hv with h | h
    · exact common z k v h
    obtain ⟨w,hw,e⟩ := (mem_filter.mp k).2
    exact (card_le_one.mp (show T.card ≤ 1 by omega) w hw v h) ▸ e
  have many : 1 < ((A \ D) \ B).card := by
    rw [card_sdiff_of_subset (show B ⊆ A \ D from filter_subset ..)]
    have := card_sdiff_add_card_inter A D
    omega
  have good (v) (h : v ∈ (A \ D) \ B) :
      v ∈ fixed G s b ∧ G.Adj x v ∧ v ∉ D ∧ degIn G U v ≤ R.card := by
    obtain ⟨k,no⟩ := mem_sdiff.mp h
    obtain ⟨va,out⟩ := mem_sdiff.mp k
    obtain ⟨vs,e⟩ := mem_anchors.mp va
    refine ⟨mem_filter.mpr ⟨vs,?_⟩,e,out,?_⟩
    · intro rv
      apply out
      rw [eq]
      unfold Q
      rw [sel.separated.common s a.cur b x v rx rv e]
      exact mem_carrier.mpr (.inr fun _ l => (mem_anchors.mp l).2)
    apply card_le_card
    intro w hw
    obtain ⟨m,n⟩ := mem_anchors.mp hw
    exact (mem_union.mp m).resolve_right fun t => no (mem_filter.mpr ⟨k,w,t,n.symm⟩)
  obtain ⟨v,hv,w,hw,ne⟩ := one_lt_card.mp many
  obtain ⟨vf,ev,ov,lv⟩ := good v hv
  obtain ⟨wf,ew,ow,lw⟩ := good w hw
  exact ⟨v,vf,w,wf,ne,ev,ew,ov,ow,lv,lw⟩

#print axioms Ready.qualifies
end ThreeEdges.Support.Policy
