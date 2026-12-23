import Reserved
import Qualification

/-! # Every row with two surviving highs is reserved or has a persistent domain -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

open Relation
variable {t : Sides V} {L : Finset V}

structure Ready (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) (s : Sides V) (b : Bool) (R D T : Finset V) : Prop where
  domain : P.Domain G r K b D (R ∪ T) s
  here : R ⊆ s b
  away : T ⊆ s (!b)
  size : T.card + 1 = R.card
  width : R.card + 4 ≤ D.card

theorem Ready.qualifies (a : P.Ready G r K s b R D T)
    (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (path : ReflTransGen (P.Move G r K b) s t) (xu : x ∈ R ∪ T) (xt : x ∈ t b) :
    ∃ v ∈ fixed G t b, ∃ w ∈ fixed G t b, v ≠ w ∧ G.Adj x v ∧ G.Adj x w ∧
      v ∉ D ∧ w ∉ D ∧ degIn G (R ∪ T) v ≤ R.card ∧ degIn G (R ∪ T) w ≤ R.card := by
  apply (a.domain.along m sel path).qualify sel m _ a.width xu xt
  rw [card_union_of_disjoint ((a.domain.cur.1.1.1 b).1.disj.mono a.here a.away)]
  have := a.size
  omega

/-- Any surviving high can use any spare. The same domain gives the
return trials. The mate need only be a member currently here. -/
theorem Ready.depart (a : P.Ready G r K s b R D T)
    (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (path : ReflTransGen (P.Move G r K b) s t) (sink : Sink (P.Move G r K b) t)
    (j : Witness G (t b) J W) (high : Surviving J W x)
    (xu : x ∈ R ∪ T) (yu : y ∈ R ∪ T) (yt : y ∈ t b) (ne : y ≠ x)
    (wu : w ∈ R ∪ T) (wt : w ∈ t (!b))
    (slack : ∀ v ∈ W, Release G (t b) v → v ∉ L → 5 ≤ degIn G W v) :
    let z := exchange t b x w
    P.Move G r K b t z ∧ P.Domain G r K b D (R ∪ T) z ∧
    ∃ p : ThreeEdges.Walk G (W.erase x) L x, ∀ v ∈ (R ∪ T) ∩ z b, p.trial v x :=
  (a.domain.along m sel path).depart m sel sink j high.1 high.2.1 (.inl high.2.2) xu yu yt ne wu wt slack

theorem Selected.classify (sel : P.Selected G r K) (m : Reverse.Minimum G)
    (cur : (P.chosen G r).current K s) (j : Witness G (s b) J W)
    (xs : x ∈ R) (row : Row G (s b) R x)
    (hu : u ∈ R) (hv : v ∈ R) (ne : u ≠ v)
    (su : Surviving J W u) (sv : Surviving J W v) :
    P.Reserved G s b J W R ∨ ∃ T, P.Ready G r K s b R (carrier G (anchors G (s (!b)) x)) T := by
  classical
  let Q := anchors G (s (!b)) x
  have rx := (row _ xs).1
  have c := cur.1.1.1
  have q := rx.face m c
  have here : R ⊆ s b := fun _ h => (row _ h).1.1
  have width : R.card + 4 ≤ (carrier G Q).card := by
    have sub : R ⊆ carrier G Q := by
      intro z hz
      unfold Q
      rw [row.common sel cur xs hz]
      exact mem_carrier.mpr (.inr fun _ h => (mem_anchors.mp h).2)
    have le := card_le_card (union_subset sub (contained G Q))
    rw [card_union_of_disjoint ((c b).1.disj.mono here q.sub),q.four.card_eq] at le
    exact le
  have finish (B : Finset V) (sub : B ⊆ Q) (num : R.card ≤ B.card + 1)
      (a : P.Domain G r K b (carrier G Q) (R ∪ B) s) :
      ∃ T, P.Ready G r K s b R (carrier G Q) T := by
    obtain ⟨T,tb,size⟩ := exists_subset_card_eq (show R.card - 1 ≤ B.card by omega)
    have pos := card_pos.mpr (show R.Nonempty from ⟨x,xs⟩)
    exact ⟨T,a.restrict (union_subset_union Subset.rfl tb),here,tb.trans (sub.trans q.sub),
      by omega,width⟩
  by_cases clear : ∀ z ∈ R, P.clear G s b z
  · obtain ⟨B,sub,num,_,a⟩ := sel.domain m cur xs
      (fun z h => ⟨(row _ h).1,clear _ h,(row _ h).2⟩)
    rw [label_eq m sel.best cur.1.1 (mobile_of_clear m sel.best sel.backed cur.1.1 rx (clear _ xs)) rx] at a
    exact .inr (finish B sub num a)
  push Not at clear
  obtain ⟨z,hz,off⟩ := clear
  have row' := row.pivot sel m cur xs hz
  by_cases big : Large G z
  · obtain ⟨B,sub,num,a⟩ := sel.paired m cur hz row' big off
    rw [← row.common sel cur xs hz] at sub a
    exact .inr (finish B sub num a)
  exact .inl (sel.reserve m cur j hz row' big off hu hv ne su sv)

/-- The maximal group is obtained directly from a single witness edge. -/
noncomputable def releaseGroup (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (x : V) := by
  classical
  exact X.filter fun v => Release G X v ∧ (v = x ∨ G.Adj x v)

theorem Selected.group_cases (sel : P.Selected G r K) (m : Reverse.Minimum G)
    (cur : (P.chosen G r).current K s) (j : Witness G (s b) J W)
    (sx : Surviving J W x) (sy : Surviving J W y) (xy : J.Adj x y) :
    let R := releaseGroup G (s b) x
    R ⊆ W ∧ (P.Reserved G s b J W R ∨
      ∃ T, P.Ready G r K s b R (carrier G (anchors G (s (!b)) x)) T) := by
  classical
  intro R
  have p := (cur.1.1.1 b).1
  have ax := j.saturated p (m.degree_le _) sx.1 sx.2.1
  have ay := j.saturated p (m.degree_le _) sy.1 sy.2.1
  have hx : x ∈ R := mem_filter.mpr ⟨j.sub sx.1,⟨j.sub sx.1,ax.1⟩,.inl rfl⟩
  have hy : y ∈ R := mem_filter.mpr ⟨j.sub sy.1,⟨j.sub sy.1,ay.1⟩,.inr (j.edges xy)⟩
  have row : Row G (s b) R x := fun _ h => (mem_filter.mp h).2
  refine ⟨?_,sel.classify m cur j hx row hx hy xy.ne sx sy⟩
  intro v hv
  rcases (row _ hv).2 with rfl | e
  · exact sx.1
  exact (mem_anchors.mp (ax.2.2.1.ge (mem_anchors.mpr ⟨(row _ hv).1.1,e⟩))).1

#print axioms Ready.qualifies
#print axioms Ready.depart
#print axioms Selected.group_cases
end ThreeEdges.Support.Policy
