import FrontierCut

/-! # Two private contacts and the cost of a bypass -/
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

include m sel o sink in
/-- Any set present with w that misses its private contacts leaves
it at most three places. -/
theorem Offer.three_places (reach : ReflTransGen (P.Move G r K b) s p)
    (here : A ⊆ p b) (wp : w ∈ p b)
    (miss : Disjoint A (anchors G (fixed G s b \ W) w)) : degIn G A w ≤ 3 := by
  classical
  have cur := (o.ready.domain.along m sel reach).cur
  have rw := (o.ready.domain.along m sel reach).release _ (mem_union_right _ o.spare) wp
  have five := ((cur.1.1.1 b).1.opposite (m.degree_le _) wp rw.2).1
  have present : fixed G s b \ W ⊆ p b := fun _ h =>
    (mem_filter.mp ((fixed_eq m sel sink reach).ge (mem_sdiff.mp h).1)).1
  have inc := card_le_card (union_subset
    (filter_subset_filter (G.Adj w) here) (filter_subset_filter (G.Adj w) present))
  unfold anchors at miss
  rw [card_union_of_disjoint (miss.mono_left (filter_subset ..))] at inc
  have two := o.two_outside m sel
  unfold degIn anchors at two five ⊢
  omega

include m sel o sink d next in
theorem Offer.three_old : degIn G (W.erase x) w ≤ 3 := by
  obtain ⟨_,here,stay⟩ := d.still_out m sel next .refl
  exact o.three_places m sel sink (d.return_path next .refl) stay here
    (disjoint_sdiff.mono (erase_subset ..) (filter_subset ..))

include m sel sink d next path cur f in
theorem Departure.spent :
    crossing G (W.erase x ∩ T) ((T \ W.erase x).erase w) ≤ exits G s b W W := by
  rw [← card_cutEdges,exits,← card_cutEdges]
  exact card_le_card (d.cut_sub m sel sink next path cur f).1

include m sel sink o d next path cur f in
theorem Offer.contact_cost (touch : (W.erase x ∩ T).Nonempty)
    (col : ColOn G (W.erase x) 4) (few : exits G s b W W ≤ 3) :
    w ∈ T ∧ 2 ≤ crossing G (W.erase x ∩ T) ((T \ W.erase x).erase w) ∧
      2 ≤ exits G t b T (W.erase x ∩ T) := by
  have small := o.three_old m sel sink d next
  have out : w ∉ W.erase x := fun k => o.away (d.witness.sub (mem_of_mem_erase k))
  have le : crossing F (W.erase x ∩ T) ((T \ W.erase x).erase w) ≤
      crossing G (W.erase x ∩ T) ((T \ W.erase x).erase w) := by
    rw [← card_cutEdges,← card_cutEdges]
    apply card_le_card
    intro i hi
    obtain ⟨k,l,e⟩ := mem_cutEdges.mp hi
    exact mem_cutEdges.mpr ⟨k,l,f.edges e⟩
  have wt := contact_includes f touch (le.trans
    ((d.spent m sel sink next path cur f).trans few)) col
  exact ⟨wt,(beyond_split f (capJ m cur f) wt touch out small).trans le,
    d.back_of_small m sel sink next path cur f wt touch
      ((degIn_mono inter_subset_left _).trans small)⟩

include m sel d next path other in
theorem Departure.rival_across (diff : w ≠ q) : q ∉ t b := by
  obtain ⟨j,rj,xj⟩ := other.mate
  exact d.parked_until m sel next path rj xj.ne.symm (other.all_contacts m rj.1 xj).1
    ((other.meets m sel rj xj.ne.symm).mp xj).symm other.outside diff.symm

include m sel sink o rival d next path f other after diff in
omit [DecidableRel F.Adj] in
/-- The rival has at most three contacts even in the union of the
old remainder and the entire first exterior, including new arrivals. -/
theorem Offer.three_union :
    degIn G (W.erase x ∪ (T \ W.erase x).erase w) q ≤ 3 := by
  classical
  let D := W.erase x ∪ (T \ W.erase x).erase w
  let Z := anchors G (fixed G s b \ W) q
  have out := d.rival_across m sel next path other diff
  have miss : Disjoint D Z := by
    refine disjoint_left.mpr ?_
    intro i h k
    obtain ⟨iz,e⟩ := mem_anchors.mp k
    obtain ⟨fix,no⟩ := mem_sdiff.mp iz
    have ib := (mem_union.mp h).resolve_left (fun a => no (mem_of_mem_erase a))
    have one : ConnOn G {i} := by
      intro c hc a ha
      rw [mem_singleton.mp hc,mem_singleton.mp ha]
    exact disjoint_left.mp (rival.absent m sel sink (singleton_subset_iff.mpr fix) one
      (mem_singleton_self _) no e (d.return_path next path) out f)
      (mem_singleton_self _) (mem_sdiff.mp (mem_of_mem_erase ib)).1
  have rep := o.replay m sel sink d next other after diff path
  obtain ⟨_,here,stay⟩ := other.still_out m sel after rep
  apply rival.three_places m sel sink (other.return_path after rep) (union_subset stay ?_) here miss
  intro i k
  simp [exchange,(mem_erase.mp k).1,f.sub (mem_sdiff.mp (mem_of_mem_erase k)).1]

#print axioms Offer.three_union
end ThreeEdges.Support.Policy
