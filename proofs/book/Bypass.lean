import ReplayFront

/-! # Two more edges, wherever the rival goes -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation TwoExits
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t p : Sides V} {b : Bool}
    {x w q : V} {J F I : SimpleGraph V} [DecidableRel J.Adj]
    [DecidableRel F.Adj] [DecidableRel I.Adj]
    {W T B Y S A C : Finset V} {K : Holds V}

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s)
    (o : P.Offer G r K s b w W) (rival : P.Offer G r K s b q W)
    (d : P.Departure G r K s b x w J W)
    (next : (P.chosen G r).current K (exchange s b x w))
    (path : ReflTransGen (P.MoveAvoiding G r K b (W.erase x)) (exchange s b x w) t)
    (cur : (P.chosen G r).current K t) (f : Witness G (t b) F T)
    (other : P.Departure G r K s b x q J W)
    (after : (P.chosen G r).current K (exchange s b x q)) (diff : w ≠ q)
    (defB : B = (T \ W.erase x).erase w)
    (steps : ReflTransGen (P.MoveAvoiding G r K b (W.erase x)) (exchange t b w q) p)
    (now : (P.chosen G r).current K p) (j : Witness G (p b) I Y)
include m sel o sink d next path cur f other after diff defB steps now j

/-- The edges from the old remainder to a new region C and the edges
already spent on B are disjoint subsets of the original exits. -/
theorem Offer.unused (sub : C ⊆ (Y \ W.erase x).erase q) (fresh : Disjoint B C) :
    crossing G (W.erase x ∩ T) B + crossing I (W.erase x ∩ Y) C ≤ exits G s b W W := by
  have pre := o.replay m sel sink d next other after diff path
  have first := (d.cut_sub m sel sink next path cur f).1
  rw [← defB] at first
  have second := (other.cut_sub m sel sink after (pre.trans steps) now j).1
  have dis : Disjoint (cutEdges G (W.erase x ∩ T) B) (cutEdges I (W.erase x ∩ Y) C) := by
    apply Finset.disjoint_left.mpr
    intro e k l
    exact Finset.disjoint_left.mp fresh (mem_cutEdges.mp k).2.1 (mem_cutEdges.mp l).2.1
  rw [exits,← card_cutEdges,← card_cutEdges,← card_cutEdges,← card_union_of_disjoint dis]
  apply card_le_card
  refine union_subset first ?_
  intro e h
  obtain ⟨i,l,a⟩ := mem_cutEdges.mp h
  exact second (mem_cutEdges.mpr ⟨i,sub l,j.edges a⟩)

include rival in
/-- A bypass costs two *unused* exits, independently of the number
of exits at the start. If q is absent it costs at least four. -/
theorem Offer.bypass (touch : (W.erase x ∩ Y).Nonempty) (col : ColOn G (W.erase x) 4)
    (miss : Disjoint B Y) :
    crossing G (W.erase x ∩ T) B + 2 ≤ exits G s b W W := by
  have paid := o.unused m sel sink d next path cur f other after diff defB steps now j
    Subset.rfl (miss.mono_right ((erase_subset ..).trans sdiff_subset))
  apply le_trans _ paid
  apply Nat.add_le_add_left
  by_contra! lt
  have qy := contact_includes (q := q) j touch (by omega) col
  have out : q ∉ W.erase x := fun k => rival.away (d.witness.sub (mem_of_mem_erase k))
  exact (not_le.mpr lt) (beyond_split j (capJ m now j) qy touch out
    (rival.three_old m sel sink other after))

include rival in
/-- Pass the boundary outwards. The rival needs two edges into
new territory, paid by unused old exits or exits from B. -/
theorem Offer.fresh_cut (touch : (W.erase x ∩ Y).Nonempty)
    (qy : q ∈ Y) (colour : ColOn G B 4) :
    crossing G (W.erase x ∩ T) B + 2 ≤ exits G s b W W + exits G t b T B := by
  classical
  let A := W.erase x
  let C := (Y \ (A ∪ B)).erase q
  have dis : Disjoint (A ∪ B) C := disjoint_sdiff.mono_right (erase_subset ..)
  have sub : C ⊆ (Y \ A).erase q :=
    erase_subset_erase _ (sdiff_subset_sdiff Subset.rfl subset_union_left)
  have spent := o.unused m sel sink d next path cur f other after diff defB steps now j
    sub (dis.mono_left subset_union_right)
  have le := d.spent m sel sink next path cur f
  rw [← defB] at le
  by_cases high : 4 ≤ exits G t b T B
  · omega
  have stay := o.keep_outer m sel sink d next path cur f other after diff defB steps colour (by omega)
  have more := o.pay_outer m sel sink d next path cur f other after diff defB steps now j
    stay ((erase_subset ..).trans sdiff_subset) dis
  have qt := d.rival_across m sel next path other diff
  have out : q ∉ A ∪ B := by
    intro h
    rcases mem_union.mp h with k|k
    · exact rival.away (d.witness.sub (mem_of_mem_erase k))
    exact qt (f.sub (mem_sdiff.mp (mem_of_mem_erase (defB.le k))).1)
  have small := o.three_union m sel sink rival d next path f other after diff
  rw [← defB] at small
  have lo : 2 ≤ crossing I ((A ∪ B) ∩ Y) C :=
    beyond_split j (capJ m now j) qy (touch.mono (inter_subset_inter_right subset_union_left)) out small
  have sep : Disjoint A B := by
    rw [defB]
    exact disjoint_sdiff.mono_right (erase_subset ..)
  have add : crossing I ((A ∪ B) ∩ Y) C = crossing I (A ∩ Y) C + crossing I (B ∩ Y) C := by
    rw [union_inter_distrib_right]
    unfold crossing
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => degIn_union (sep.mono inter_subset_left inter_subset_left) i
  rw [add] at lo
  change crossing I (B ∩ Y) C ≤ exits G t b T B at more
  change 2 ≤ crossing I (W.erase x ∩ Y) C + crossing I (B ∩ Y) C at lo
  clear add
  omega

#print axioms Offer.bypass
#print axioms Offer.fresh_cut
end ThreeEdges.Support.Policy
