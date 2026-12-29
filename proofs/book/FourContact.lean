import ReplayCharge

/-! # What can keep a return at four exits? -/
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

/-- No proper four-cut. A fifth exit is allowed only when the
witness contains the replacement. -/
def ThinReturn (G : SimpleGraph V) [DecidableRel G.Adj] (t : Sides V) (b : Bool)
    (F : SimpleGraph V) [DecidableRel F.Adj] (T : Finset V) (w : V) : Prop :=
  ¬ ProperFour F T ∧ exits G t b T T ≤ 5 ∧
    ∀ H U, Witness G (t b) H U → U ⊆ T → w ∉ U → exits G t b U U ≤ 4

include m sel cur f in
theorem ThinReturn.outer_colour (thin : ThinReturn G t b F T w)
    (away : w ∉ B) (part : B ⊆ T) (size : 2 ≤ (T \ B).card) : ColOn G B 4 := by
  classical
  by_contra bad
  obtain ⟨U,ub,H,le,k,_⟩ := exists_criticalOn bad
  have ut := ub.trans part
  have h : Witness G (t b) H U := ⟨ut.trans f.sub,le,k⟩
  obtain ⟨i,hi⟩ := k.crit.nonempty
  have large : 2 ≤ U.card := le_trans (by decide : 2 ≤ 4)
    ((k.min_degree hi).trans (card_le_card (filter_subset ..)))
  have five := five_of_no_four f.critical thin.1 ut large
    (size.trans (card_le_card (sdiff_subset_sdiff Subset.rfl ub)))
  have lo : 5 ≤ exits G t b U U := by
    unfold exits
    apply five.trans
    rw [← card_cutEdges,← card_cutEdges]
    apply card_le_card
    intro e he
    obtain ⟨su,eo,adj⟩ := mem_cutEdges.mp he
    obtain ⟨et,off⟩ := mem_sdiff.mp eo
    have no : e.1 ∉ fixed G t b := fun fix => off
      (fixed_keeps m sel cur cur .refl f h (ut su) su fix (f.sub et) (.inl et) (f.edges adj))
    exact mem_cutEdges.mpr ⟨mem_sdiff.mpr ⟨su,no⟩,mem_sdiff.mpr ⟨f.sub et,off⟩,f.edges adj⟩
  exact (by decide : ¬ 5 ≤ 4) (lo.trans (thin.2.2 H U h ut (fun k => away (ub k))))

include m sel sink d next path cur f hit

/-- Even a return omitting its replacement must contain several old
vertices. Otherwise its old vertices cannot supply the critical cut. -/
theorem Departure.missing_size (out : w ∉ T) : 4 ≤ (W.erase x ∩ T).card := by
  let S := W.erase x ∩ T
  by_cases all : T ⊆ S
  · obtain ⟨v,h⟩ := hit
    exact (f.critical.min_degree (mem_inter.mp h).2).trans
      (card_le_card ((filter_subset ..).trans all))
  have lo := f.critical.cut_sdiff (show S ⊂ T from ⟨inter_subset_right,all⟩) hit
  have eq : T \ S = (T \ W.erase x).erase w := by
    rw [erase_eq_of_notMem (fun h => out (mem_sdiff.mp h).1)]
    ext; simp [S]; tauto
  rw [eq,← card_cutEdges] at lo
  apply lo.trans
  apply le_trans _ (exits_le_vertices m d.cur d.witness
    (show S ⊆ W from inter_subset_left.trans (erase_subset ..)))
  rw [exits,← card_cutEdges]
  apply card_le_card
  intro e k
  obtain ⟨i,z,a⟩ := mem_cutEdges.mp k
  obtain ⟨v,u,g⟩ := mem_cutEdges.mp ((d.cut_sub m sel sink next path cur f).1
    (mem_cutEdges.mpr ⟨i,z,f.edges a⟩))
  exact mem_cutEdges.mpr ⟨mem_sdiff.mpr ⟨i,(mem_sdiff.mp v).2⟩,u,g⟩

include o in
theorem Offer.thin_contact (no : ¬ ProperFour J W) (thin : ThinReturn G t b F T w) :
    let A := W.erase x
    let S := A ∩ T
    let B := (T \ A).erase w
    (A \ S).Nonempty ∧ w ∈ T ∧ ColOn G B 4 ∧ exits G t b T B ≤ 3 := by
  classical
  intro A S B
  have small := (degIn_mono (show S ⊆ A from inter_subset_left) w).trans
    (o.three_old m sel sink d next)
  have tr := d.reverse_at m sel sink next path cur
  have lost : (A \ S).Nonempty := by
    apply sdiff_nonempty.mpr
    intro le
    have inc : anchors J W x ⊆ anchors G S w := by
      intro i k
      have ia := anchors_subset_erase J W x k
      have wi := tr.sees m sel f (mem_inter.mp (le ia)).2
        (fun eq => d.outside (eq ▸ d.witness.sub (mem_of_mem_erase ia))) (d.witness.edges (mem_anchors.mp k).2)
      exact mem_anchors.mpr ⟨le ia,wi⟩
    exact (by decide : ¬ 5 ≤ 3) (d.high.trans ((card_le_card inc).trans small))
  have wt : w ∈ T := by
    by_contra out
    have few := thin.2.2 F T f Subset.rfl out
    have large := d.missing_size m sel sink next path cur f hit out
    have eq : insert x A = W := insert_erase d.mem
    have lo := five_at_deleted (show CriticalOn J (insert x A) by rw [eq]; exact d.witness.critical)
      (by rwa [eq]) (notMem_erase _ _) (show S ⊆ A from inter_subset_left)
      (le_trans (by decide : 2 ≤ 4) large) lost
    rw [show A \ S = A \ T by ext; simp [S]] at lo
    exact (by decide : ¬ 5 ≤ 4) (lo.trans ((d.missing_bound m sel sink next path cur f out).trans few))
  have bo : B ⊆ T := (erase_subset ..).trans sdiff_subset
  have sep : Disjoint S B := disjoint_sdiff.mono inter_subset_left (erase_subset ..)
  have size : 2 ≤ (T \ B).card := by
    obtain ⟨v,h⟩ := hit
    have ne : w ≠ v := fun eq => d.outside (eq.symm ▸
      d.witness.sub (mem_of_mem_erase (mem_inter.mp h).1))
    exact one_lt_card.mpr ⟨w,mem_sdiff.mpr ⟨wt,notMem_erase _ _⟩,v,
      mem_sdiff.mpr ⟨(mem_inter.mp h).2,Finset.disjoint_left.mp sep h⟩,ne⟩
  refine ⟨lost,wt,thin.outer_colour m sel cur f (notMem_erase _ _) bo size,?_⟩
  have add : exits G t b T S + exits G t b T B ≤ 5 := (exits_add inter_subset_right bo sep).trans thin.2.1
  have back := d.back_of_small m sel sink next path cur f wt hit small
  change 2 ≤ exits G t b T S at back
  omega

#print axioms Offer.thin_contact
end ThreeEdges.Support.Policy
