import ThreeBeyond

/-! # The price of crossing a previous return -/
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
variable (o : P.Offer G r K s b w W) (rival : P.Offer G r K s b q W)
    (diff : w ≠ q)
    (steps : ReflTransGen (P.MoveAvoiding G r K b (W.erase x)) (exchange t b w q) p)

include m cur f in
/-- Each release in a witness has room for at most one exit. -/
theorem exits_le_vertices (sub : S ⊆ T) : exits G t b T S ≤ S.card := by
  classical
  unfold exits
  rw [crossing_comm]
  apply le_trans _ (card_le_card (sdiff_subset (s := S) (t := fixed G t b)))
  unfold crossing
  refine (sum_le_card_nsmul _ _ 1 ?_).trans (by simp)
  intro i hi
  obtain ⟨h,no⟩ := mem_sdiff.mp hi
  have rel : Release G (t b) i := by_contra fun bad => no (mem_filter.mpr ⟨f.sub (sub h),bad⟩)
  have lo : 4 ≤ degIn G T i := (f.critical.min_degree (sub h)).trans (card_le_card fun _ k =>
    mem_anchors.mpr ⟨(mem_anchors.mp k).1,f.edges (mem_anchors.mp k).2⟩)
  have total := degIn_union (G := G) (disjoint_sdiff (s := T) (t := t b)) i
  rw [union_sdiff_of_subset f.sub] at total
  have := ((cur.1.1.1 b).1.opposite (m.degree_le _) rel.1 rel.2).1
  omega

include m sel sink d next path cur f other after walk now j
/-- Charge all edges to fresh territory at once. Sources outside T
are charged to W. The other sources cost exits of T in addition to
the old cut and the missing row mates. -/
theorem Departure.charge_fresh {M : Finset V} (row : M ⊆ anchors G (W.erase x) w)
    (wt : w ∈ T) (sub : C ⊆ (Y \ W.erase x).erase q)
    (fresh : Disjoint ((T \ W.erase x).erase w) C) :
    let A := W.erase x
    let S := A ∩ T
    let R := A ∩ Y
    crossing J S (A \ S) + (M \ S).card + crossing I R C +
      exits G t b T ((T \ A).erase w) ≤ exits G t b T T + exits G s b W (R \ S) := by
  classical
  intro A S R
  let B := (T \ A).erase w
  let D := (M \ S).image (Prod.mk w)
  let E := cutEdges I (R ∩ S) C
  let L := cutEdges J S (A \ T)
  let H := cutEdges G (insert w S \ fixed G t b) (t b \ T)
  have old := (other.cut_sub m sel sink after walk now j).1
  have inc : cutEdges I R C ⊆ exitSet G s b W := by
    intro e k
    obtain ⟨a,c,h⟩ := mem_cutEdges.mp k
    exact old (mem_cutEdges.mpr ⟨a,sub c,j.edges h⟩)
  have extra : cutEdges I (R \ S) C ⊆ cutEdges G ((R \ S) \ fixed G s b) (s b \ W) := by
    intro e k
    obtain ⟨a,c,h⟩ := mem_cutEdges.mp k
    obtain ⟨v,z,g⟩ := mem_cutEdges.mp (inc (mem_cutEdges.mpr ⟨sdiff_subset a,c,h⟩))
    exact mem_cutEdges.mpr ⟨mem_sdiff.mpr ⟨a,(mem_sdiff.mp v).2⟩,z,g⟩
  have es : E ⊆ H := by
    intro e k
    obtain ⟨a,c,h⟩ := mem_cutEdges.mp k
    obtain ⟨ar,as'⟩ := mem_inter.mp a
    obtain ⟨v,z,g⟩ := mem_cutEdges.mp (inc (mem_cutEdges.mpr ⟨ar,c,h⟩))
    obtain ⟨iw,no⟩ := mem_sdiff.mp v
    obtain ⟨here,off⟩ := mem_sdiff.mp z
    have ri : Release G (s b) e.1 :=
      by_contra fun bad => no (mem_filter.mpr ⟨d.witness.sub iw,bad⟩)
    have ia := (mem_inter.mp as').1
    have star := quiet_star m sel path ia (d.persists m sel next ri (mem_erase.mp ia).1)
    have jp : e.2 ∈ t b := by
      have ne : e.2 ≠ x := fun eq => off (eq.symm ▸ d.mem)
      exact (mem_anchors.mp (star.2.ge (mem_anchors.mpr ⟨by simp [exchange,ne,here],g⟩))).1
    have jo : e.2 ∉ T := fun k' => Finset.disjoint_left.mp fresh
      (mem_erase.mpr ⟨fun eq => d.outside (eq ▸ here),
        mem_sdiff.mpr ⟨k',fun ha => off (mem_of_mem_erase ha)⟩⟩) c
    exact mem_cutEdges.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem as',
      fun fix => (mem_filter.mp fix).2 star.1⟩,mem_sdiff.mpr ⟨jp,jo⟩,g⟩
  have tr := d.reverse_at m sel sink next path cur
  have stay := (d.still_out m sel next path).2.2
  have ds : D ⊆ H := by
    intro e h
    obtain ⟨v,k,rfl⟩ := mem_image.mp h
    obtain ⟨vm,no⟩ := mem_sdiff.mp k
    obtain ⟨va,wv⟩ := mem_anchors.mp (row vm)
    exact mem_cutEdges.mpr ⟨mem_sdiff.mpr ⟨mem_insert_self ..,fun fix => (mem_filter.mp fix).2 tr.rel⟩,
      mem_sdiff.mpr ⟨stay va,fun vt => no (mem_inter.mpr ⟨va,vt⟩)⟩,wv⟩
  have ls : L ⊆ H := by
    intro e he
    obtain ⟨a,b,c⟩ := mem_cutEdges.mp (d.back_set m sel next path cur f he)
    exact mem_cutEdges.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem (mem_cutEdges.mp he).1,
      (mem_sdiff.mp a).2⟩,b,c⟩
  have ld : Disjoint L D := by
    apply Finset.disjoint_left.mpr
    intro e h k
    obtain ⟨v,_,rfl⟩ := mem_image.mp k
    exact d.outside (d.witness.sub (mem_of_mem_erase (mem_inter.mp (mem_cutEdges.mp h).1).1))
  have le : Disjoint (L ∪ D) E := by
    apply Finset.disjoint_left.mpr
    intro e h k
    have off := (mem_sdiff.mp (mem_of_mem_erase (sub (mem_cutEdges.mp k).2.1))).2
    rcases mem_union.mp h with l|u
    · exact off (mem_sdiff.mp (mem_cutEdges.mp l).2.1).1
    obtain ⟨v,i,rfl⟩ := mem_image.mp u
    exact off (mem_anchors.mp (row (mem_sdiff.mp i).1)).1
  have cost := card_le_card (union_subset (union_subset ls ds) es)
  have eq : D.card = (M \ S).card := card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
  rw [card_union_of_disjoint le,card_union_of_disjoint ld,eq] at cost
  unfold L E H at cost
  rw [card_cutEdges,card_cutEdges,card_cutEdges] at cost
  have pay := card_le_card extra
  rw [card_cutEdges,card_cutEdges] at pay
  have add := exits_add (G := G) (t := t) (b := b) (T := T) (S := insert w S) (B := B)
    (insert_subset wt inter_subset_right) ((erase_subset ..).trans sdiff_subset)
    (disjoint_insert_left.mpr ⟨notMem_erase _ _,disjoint_sdiff.mono inter_subset_left (erase_subset ..)⟩)
  have split : crossing I R C = crossing I (R \ S) C + crossing I (R ∩ S) C := by
    rw [crossing_comm,crossing_comm I (R \ S),crossing_comm I (R ∩ S)]
    unfold crossing
    rw [← sum_union (disjoint_sdiff.symm.mono_right inter_subset_right),sdiff_union_inter]
  rw [show A \ S = A \ T by ext; simp [S],split]
  unfold exits at add ⊢
  unfold B at add
  omega


include o rival diff steps touch in
/-- No containment assumption and no upper bound on either exit count. -/
theorem Offer.replay_charge {M : Finset V} (row : M ⊆ anchors G (W.erase x) w)
    (no : ¬ ProperFour I Y) (wt : w ∈ T) (qy : q ∈ Y) (colour : ColOn G ((T \ W.erase x).erase w) 4) :
    let A := W.erase x
    let S := A ∩ T
    let R := A ∩ Y
    crossing J S (A \ S) + (M \ S).card + 3 ≤ exits G t b T T + exits G s b W (R \ S) := by
  classical
  intro A S R
  let B := (T \ A).erase w
  let C := (Y \ (A ∪ B)).erase q
  have dis : Disjoint (A ∪ B) C := disjoint_sdiff.mono_right (erase_subset ..)
  have sub : C ⊆ (Y \ A).erase q :=
    erase_subset_erase _ (sdiff_subset_sdiff Subset.rfl subset_union_left)
  have cost : crossing J S (A \ S) + (M \ S).card + crossing I R C +
      exits G t b T B ≤ exits G t b T T + exits G s b W (R \ S) :=
    d.charge_fresh m sel sink next path cur f other after walk now j row wt sub
      (dis.mono_left subset_union_right)
  by_cases large : 4 ≤ exits G t b T B
  · omega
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
  have lo : 3 ≤ crossing I ((A ∪ B) ∩ Y) C :=
    three_beyond j no (capJ m now j) qy (touch.mono (inter_subset_inter_right subset_union_left)) out three
  have sep : Disjoint A B := disjoint_sdiff.mono_right (erase_subset ..)
  have add : crossing I ((A ∪ B) ∩ Y) C = crossing I R C + crossing I (B ∩ Y) C := by
    rw [union_inter_distrib_right]
    unfold crossing
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => degIn_union (sep.mono inter_subset_left inter_subset_left) i
  rw [add] at lo
  omega

#print axioms Offer.replay_charge
end ThreeEdges.Support.Policy
