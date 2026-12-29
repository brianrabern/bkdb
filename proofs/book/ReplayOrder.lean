import NoBypass

/-! # Small returns must grow strictly under replay -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation TwoExits
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t p : Sides V} {b : Bool}
    {x w q : V} {J F I : SimpleGraph V} [DecidableRel J.Adj]
    [DecidableRel F.Adj] [DecidableRel I.Adj]
    {W T B Y S A C : Finset V} {K : Holds V}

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
    (diff : w ≠ q)
    (steps : ReflTransGen (P.MoveAvoiding G r K b (W.erase x)) (exchange t b w q) p)
include m sel sink d next path cur f other after walk now j hit touch few o rival diff steps

/-- Under containment of old parts, at most one edge can go beyond
the first witness. The rival's private contacts require at least two. -/
theorem Offer.not_smaller (colour : ColOn G ((T \ W.erase x).erase w) 4)
    (qy : q ∈ Y) : ¬ W.erase x ∩ Y ⊆ W.erase x ∩ T := by
  classical
  intro le
  let A := W.erase x
  let B := (T \ A).erase w
  let C := (Y \ (A ∪ B)).erase q
  have dis : Disjoint (A ∪ B) C := disjoint_sdiff.mono_right (erase_subset ..)
  have sub : C ⊆ (Y \ A).erase q :=
    erase_subset_erase _ (sdiff_subset_sdiff Subset.rfl subset_union_left)
  have cap := o.missed_plus m sel sink other after walk now j d next path cur f hit few le
  have inc : cutEdges I (A ∩ Y) C ⊆ used G A Y q \ used G A T w := by
    intro e h
    obtain ⟨ay,c,adj⟩ := mem_cutEdges.mp h
    exact mem_sdiff.mpr ⟨mem_cutEdges.mpr ⟨ay,sub c,j.edges adj⟩,
      fun old => Finset.disjoint_left.mp dis (mem_union_right _ (mem_cutEdges.mp old).2.1) c⟩
  have pay := card_le_card inc
  rw [card_cutEdges] at pay
  have bound : crossing I (A ∩ Y) C + exits G t b T B ≤ 1 :=
    (Nat.add_le_add_right pay _).trans cap
  have stay := o.keep_outer m sel sink d next path cur f other after diff
    (B := B) rfl steps colour (by omega)
  have more := o.pay_outer m sel sink d next path cur f other after diff (B := B) rfl
    steps now j stay ((erase_subset ..).trans sdiff_subset) dis
  change crossing I (B ∩ Y) C ≤ exits G t b T B at more
  have qt := d.rival_across m sel next path other diff
  have out : q ∉ A ∪ B := by
    intro h
    rcases mem_union.mp h with k|k
    · exact rival.away (d.witness.sub (mem_of_mem_erase k))
    exact qt (f.sub (mem_sdiff.mp (mem_of_mem_erase k)).1)
  have three := o.three_union m sel sink rival d next path f other after diff
  have lo : 2 ≤ crossing I ((A ∪ B) ∩ Y) C :=
    beyond_split j (capJ m now j) qy (touch.mono (inter_subset_inter_right subset_union_left)) out three
  have sep : Disjoint A B := disjoint_sdiff.mono_right (erase_subset ..)
  have add : crossing I ((A ∪ B) ∩ Y) C = crossing I (A ∩ Y) C + crossing I (B ∩ Y) C := by
    rw [union_inter_distrib_right]
    unfold crossing
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => degIn_union (sep.mono inter_subset_left inter_subset_left) i
  rw [add] at lo
  omega

omit now j touch walk rival hit few in
/-- The original returning witness can be restored on the other side
of the replay square, even after the rival has made further moves. -/
theorem Offer.restore_of_outer (bound : exits G t b T ((T \ W.erase x).erase w) ≤ 3)
    (colour : ColOn G ((T \ W.erase x).erase w) 4) :
    Witness G (exchange p b q w b) F T := by
  let B := (T \ W.erase x).erase w
  have stay := o.keep_outer m sel sink d next path cur f other after diff (B := B) rfl
    steps colour bound
  have pre := o.replay m sel sink d next other after diff path
  have old := (other.still_out m sel after (pre.trans steps)).2.2
  have away := d.rival_across m sel next path other diff
  refine ⟨?_,f.edges,f.critical⟩
  intro i it
  by_cases iw : i = w
  · simp [exchange,iw]
  have keep : i ∈ p b := by
    by_cases ia : i ∈ W.erase x
    · exact old ia
    exact stay (mem_erase.mpr ⟨iw,mem_sdiff.mpr ⟨it,ia⟩⟩)
  have iq : i ≠ q := fun eq => away (eq ▸ f.sub it)
  simp [exchange,iq,keep]

omit now j touch walk rival hit in
theorem Offer.restore (colour : ColOn G ((T \ W.erase x).erase w) 4) :
    Witness G (exchange p b q w b) F T := by
  let B := (T \ W.erase x).erase w
  have sub : B ⊆ T := (erase_subset ..).trans sdiff_subset
  have bound : exits G t b T B ≤ 3 :=
    le_trans (show exits G t b T B ≤ exits G t b T T by
      unfold exits
      rw [← card_cutEdges,← card_cutEdges]
      apply card_le_card
      intro e h
      obtain ⟨a,k,l⟩ := mem_cutEdges.mp h
      exact mem_cutEdges.mpr ⟨sdiff_subset_sdiff sub Subset.rfl a,k,l⟩) few
  exact o.restore_of_outer m sel sink d next path cur f other after diff steps bound colour

#print axioms Offer.not_smaller
#print axioms Offer.restore
end ThreeEdges.Support.Policy
