import PrivateSides
import ExitReduction

/-! # A target seen under a rival replacement rules out the immediate four -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation TwoExits
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t p : Sides V} {b : Bool}
    {x v z w y u a q : V} {J F I : SimpleGraph V} [DecidableRel J.Adj]
    [DecidableRel F.Adj] {W T B Y : Finset V} {K : Holds V}

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
include m sel

/-- A rival cannot bring w across before touching the old shore.
It suffices to keep one release neighbour of w there. -/
theorem Departure.parked_until (d : P.Departure G r K s b x q J W)
    (next : (P.chosen G r).current K (exchange s b x q))
    (path : ReflTransGen (P.MoveAvoiding G r K b (W.erase x)) (exchange s b x q) p)
    (ry : Release G (s b) y) (ne : y ≠ x) (yw : y ∈ W) (hit : G.Adj y w)
    (off : w ∉ s b) (diff : w ≠ q) : w ∉ p b := by
  have star := quiet_star m sel path (mem_erase.mpr ⟨ne,yw⟩) (d.persists m sel next ry ne)
  intro wp
  have k := (mem_anchors.mp (star.2.le (mem_anchors.mpr ⟨wp,hit⟩))).1
  simp [exchange,diff,off] at k

variable (sink : Sink (P.Move G r K b) s) (o : P.Offer G r K s b w W)
    (d : P.Departure G r K s b x w J W)
    (next : (P.chosen G r).current K (exchange s b x w))
    (path : ReflTransGen (P.MoveAvoiding G r K b (W.erase x)) (exchange s b x w) t)
    (cur : (P.chosen G r).current K t) (f : Witness G (t b) F T)
    (h : Boundary F T (W.erase x ∩ T) B w u z v a)
    (fz : z ∈ fixed G t b) (fa : a ∈ fixed G t b)
include sink o d next path cur f h fz fa

/-- Even one of the two targets occurring in *any* witness while w
is absent eliminates the four-clique alternative of fixed_targets. -/
theorem Offer.smaller_of_shared (reach : ReflTransGen (P.Move G r K b) s p)
    (away : w ∉ p b) (other : Witness G (p b) I Y) (seen : z ∈ Y) :
    ∃ (U : Finset V) (L : SimpleGraph V) (_ : DecidableRel L.Adj),
      U.card < T.card ∧ U ⊆ insert w B ∧ z ∈ U ∧ Obstruction L U w := by
  classical
  rcases d.fixed_targets m sel cur f next path sink h fz fa with
    ⟨_,cl,two,old,_⟩ | smaller
  · obtain ⟨i,ib,wi⟩ := (show ∃ i ∈ B, F.Adj w i by
      obtain ⟨i,k⟩ := card_pos.mp (show 0 < (anchors F B w).card from
        lt_of_lt_of_eq (by decide : 0 < 2) two.symm)
      exact ⟨i,mem_anchors.mp k⟩)
    have conn : ConnOn G B := by
      intro l hl j hj
      by_cases e : l = j
      · subst j; exact .refl
      exact .single ⟨f.edges (cl l hl j hj e),hj⟩
    have out : i ∉ W := by
      intro iw
      have ne : i ≠ x := fun e => (mem_filter.mp (old ib)).2 (e.symm ▸ d.source m)
      exact Finset.disjoint_right.mp h.dis ib (mem_inter.mpr ⟨mem_erase.mpr ⟨ne,iw⟩,h.sub ib⟩)
    exact (Finset.disjoint_left.mp (o.absent m sel sink old conn ib out (f.edges wi)
      reach away other) (mem_cutEdges.mp h.uz).2.1 seen).elim
  · exact smaller

/-- Compare departures from the same high. The rival need not have
a tight cut, or even use z as a target. -/
theorem Offer.smaller_of_rival (other : P.Departure G r K s b x q J W)
    (after : (P.chosen G r).current K (exchange s b x q))
    (steps : ReflTransGen (P.MoveAvoiding G r K b (W.erase x)) (exchange s b x q) p)
    (diff : w ≠ q) (k : Witness G (p b) I Y) (seen : z ∈ Y) :
    ∃ (U : Finset V) (L : SimpleGraph V) (_ : DecidableRel L.Adj),
      U.card < T.card ∧ U ⊆ insert w B ∧ z ∈ U ∧ Obstruction L U w := by
  obtain ⟨y,ry,xy⟩ := d.mate
  have yw := (d.all_contacts m ry.1 xy).1
  have hit := (d.meets m sel ry xy.ne.symm).mp xy
  have away := other.parked_until m sel after steps ry xy.ne.symm yw hit.symm o.away diff
  exact o.smaller_of_shared m sel sink d next path cur f h fz fa
    (other.return_path after steps) away k seen

#print axioms Offer.smaller_of_shared
#print axioms Offer.smaller_of_rival
end ThreeEdges.Support.Policy
