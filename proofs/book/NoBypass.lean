import SpareNesting

/-! # A bypass forces four exits in one of the two returns -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation TwoExits
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t p : Sides V} {b : Bool}
    {x w q : V} {J F I : SimpleGraph V} [DecidableRel J.Adj]
    [DecidableRel F.Adj] [DecidableRel I.Adj]
    {W T B Y S A C : Finset V} {K : Holds V}

/-- The old side edges used at a return, including any host edges
omitted by the critical graph. -/
def used (G : SimpleGraph V) [DecidableRel G.Adj] (A T : Finset V) (w : V) :=
  cutEdges G (A ∩ T) ((T \ A).erase w)

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s)
    (d : P.Departure G r K s b x w J W)
    (next : (P.chosen G r).current K (exchange s b x w))
    (path : ReflTransGen (P.MoveAvoiding G r K b (W.erase x)) (exchange s b x w) t)
    (cur : (P.chosen G r).current K t) (f : Witness G (t b) F T)
    (other : P.Departure G r K s b x q J W)
    (after : (P.chosen G r).current K (exchange s b x q))
    (walk : ReflTransGen (P.MoveAvoiding G r K b (W.erase x)) (exchange s b x q) p)
    (now : (P.chosen G r).current K p) (j : Witness G (p b) I Y)
    (hit : (W.erase x ∩ T).Nonempty) (touch : (W.erase x ∩ Y).Nonempty)
    (few : exits G t b T T ≤ 3) (small : exits G p b Y Y ≤ 3)

variable (o : P.Offer G r K s b w W) (rival : P.Offer G r K s b q W)
include m sel sink d next path cur f hit few o in
/-- A small return necessarily uses two old exits even when there
are arbitrarily many to choose from. -/
theorem Offer.uses_two : 2 ≤ (used G (W.erase x) T w).card := by
  have wt := d.small_includes m sel sink next path cur f hit few
  have out : w ∉ W.erase x := fun h => d.outside (d.witness.sub (mem_of_mem_erase h))
  have low := beyond_split f (capJ m cur f) wt hit out (o.three_old m sel sink d next)
  rw [used,card_cutEdges]
  apply low.trans
  rw [← card_cutEdges,← card_cutEdges]
  apply card_le_card
  intro e h
  obtain ⟨a,b,k⟩ := mem_cutEdges.mp h
  exact mem_cutEdges.mpr ⟨a,b,f.edges k⟩

include m sel sink d next path cur f other after walk now j touch small rival in
/-- Every omitted old exit with its source still in the second witness
becomes an actual exit there, additional to the two exits back. -/
theorem Offer.missed_plus (le : W.erase x ∩ T ⊆ W.erase x ∩ Y) :
    (used G (W.erase x) T w \ used G (W.erase x) Y q).card +
      exits G p b Y ((Y \ W.erase x).erase q) ≤ 1 := by
  classical
  let E := used G (W.erase x) T w \ used G (W.erase x) Y q
  have old := (d.cut_sub m sel sink next path cur f).1
  have sub : E ⊆ cutEdges G ((W.erase x ∩ Y) \ fixed G p b) (p b \ Y) := by
    intro e h
    obtain ⟨k,miss⟩ := mem_sdiff.mp h
    obtain ⟨a,_,adj⟩ := mem_cutEdges.mp k
    obtain ⟨is',js,_⟩ := mem_cutEdges.mp (old k)
    obtain ⟨iw,no⟩ := mem_sdiff.mp is'
    obtain ⟨z,off⟩ := mem_sdiff.mp js
    obtain ⟨ia,iy⟩ := mem_inter.mp (le a)
    have ri : Release G (s b) e.1 :=
      by_contra fun bad => no (mem_filter.mpr ⟨d.witness.sub iw,bad⟩)
    have star := quiet_star m sel walk ia (other.persists m sel after ri (mem_erase.mp ia).1)
    have jp : e.2 ∈ p b := by
      have ne : e.2 ≠ x := fun eq => off (eq.symm ▸ d.mem)
      exact (mem_anchors.mp (star.2.ge (mem_anchors.mpr ⟨by simp [exchange,ne,z],adj⟩))).1
    have jo : e.2 ∉ Y := by
      intro jy
      exact miss (mem_cutEdges.mpr ⟨le a,mem_erase.mpr ⟨fun eq => other.outside (eq ▸ z),
        mem_sdiff.mpr ⟨jy,fun k => off (mem_of_mem_erase k)⟩⟩,adj⟩)
    exact mem_cutEdges.mpr ⟨mem_sdiff.mpr ⟨le a,fun fix => (mem_filter.mp fix).2 star.1⟩,
      mem_sdiff.mpr ⟨jp,jo⟩,adj⟩
  have dis : Disjoint (cutEdges J (W.erase x ∩ Y) (W.erase x \ Y)) E := by
    apply Finset.disjoint_left.mpr
    intro e h k
    have out := (mem_sdiff.mp (mem_cutEdges.mp (old (mem_sdiff.mp k).1)).2.1).2
    exact out (mem_of_mem_erase (mem_sdiff.mp (mem_cutEdges.mp h).2.1).1)
  have backSub : cutEdges J (W.erase x ∩ Y) (W.erase x \ Y) ⊆
      cutEdges G ((W.erase x ∩ Y) \ fixed G p b) (p b \ Y) := by
    intro e he
    obtain ⟨a,b,c⟩ := mem_cutEdges.mp (other.back_set m sel after walk now j he)
    exact mem_cutEdges.mpr ⟨mem_sdiff.mpr ⟨(mem_cutEdges.mp he).1,(mem_sdiff.mp a).2⟩,b,c⟩
  have cap := card_le_card (union_subset backSub sub)
  rw [card_union_of_disjoint dis,card_cutEdges,card_cutEdges] at cap
  change crossing J (W.erase x ∩ Y) (W.erase x \ Y) + E.card ≤
    exits G p b Y (W.erase x ∩ Y) at cap
  have add := (exits_add (G := G) (t := p) (b := b) (T := Y)
    (S := W.erase x ∩ Y) (B := (Y \ W.erase x).erase q)
    inter_subset_right ((erase_subset ..).trans sdiff_subset)
    (disjoint_sdiff.mono inter_subset_left (erase_subset ..))).trans small
  have qy := other.small_includes m sel sink after walk now j touch small
  have back := other.old_cut m sel sink after walk now j qy touch
    ((degIn_mono inter_subset_left _).trans (rival.three_old m sel sink other after))
  change E.card + exits G p b Y ((Y \ W.erase x).erase q) ≤ 1
  omega

variable {R D Q : Finset V}
    (rd : P.Ready G r K s b R D Q) (hx : x ∈ R) (size : 3 ≤ R.card)
    (hw : w ∈ Q) (hq : q ∈ Q)
include m sel sink d next path cur f other after walk now j hit touch few small o rival rd hx size hw hq
/-- The two walks can be chosen independently. There is no bound on
the exits of W and no colouring hypothesis on its remainder. -/
theorem Ready.common_exit :
    (used G (W.erase x) T w ∩ used G (W.erase x) Y q).Nonempty := by
  have nest := rd.nested m sel sink d next path cur f other after walk now j hit touch few small
    hx size hw hq
  by_contra! no
  rcases nest with le|le
  · have miss := rival.missed_plus m sel sink d next path cur f other after walk now j touch small le
    rw [sdiff_eq_self_of_disjoint (disjoint_iff_inter_eq_empty.mpr no)] at miss
    have := o.uses_two m sel sink d next path cur f hit few
    omega
  · have miss := o.missed_plus m sel sink other after walk now j d next path cur f hit few le
    rw [sdiff_eq_self_of_disjoint (disjoint_iff_inter_eq_empty.mpr no).symm] at miss
    have := rival.uses_two m sel sink other after walk now j touch small
    omega

#print axioms Offer.missed_plus
#print axioms Ready.common_exit
end ThreeEdges.Support.Policy
