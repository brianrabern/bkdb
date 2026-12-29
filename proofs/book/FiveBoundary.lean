import FiveReplay

/-! # All five exits come from one nontrivial cut -/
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

/-- The exits of U at t are exactly a cut of a witness at l. Only
the name of an outside endpoint may change. -/
def FiveBoundary (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) (s t : Sides V) (b : Bool) (U : Finset V) : Prop :=
  ∃ l, ReflTransGen (P.Move G r K b) s l ∧
    ∃ (L : SimpleGraph V) (_ : DecidableRel L.Adj) (Z D : Finset V) (x w : V),
      Witness G (l b) L Z ∧ D ⊆ Z ∧ D ⊆ U ∧ 2 ≤ D.card ∧ 2 ≤ (Z \ D).card ∧
      crossing L D (Z \ D) = 5 ∧
      exitSet G t b U = (cutEdges L D ((Z \ D).erase x) ∪
        (anchors L D x).image fun i => (i,w)) ∧ x ∈ Z \ D

include m sel sink d next path cur f hit o in
theorem Offer.missing_boundary (no : ¬ ProperFour J W)
    (out : w ∉ T) (few : exits G t b T T ≤ 5) :
    P.FiveBoundary G r K s t b T := by
  classical
  let A := W.erase x
  let S := A ∩ T
  let E := (anchors J S x).image fun v => (v,w)
  have far : w ∉ A := fun h => d.outside (d.witness.sub (mem_of_mem_erase h))
  have tr := d.reverse_at m sel sink next path cur
  have sub : E ⊆ exitSet G t b T := by
    intro e he
    obtain ⟨v,k,rfl⟩ := mem_image.mp he
    obtain ⟨vs,xv⟩ := mem_anchors.mp k
    have vt := (mem_inter.mp vs).2
    have wv := tr.sees m sel f vt (fun eq => out (eq ▸ vt)) (d.witness.edges xv)
    have no : v ∉ fixed G t b := fun fix => out (release_closed m cur f vt fix tr.rel wv.symm)
    exact mem_cutEdges.mpr ⟨mem_sdiff.mpr ⟨vt,no⟩,mem_sdiff.mpr ⟨tr.rel.1,out⟩,wv.symm⟩
  have dis : Disjoint (cutEdges J S (A \ T)) E := by
    apply Finset.disjoint_left.mpr
    intro e h k
    obtain ⟨v,_,rfl⟩ := mem_image.mp k
    exact far (mem_sdiff.mp (mem_cutEdges.mp h).2.1).1
  have lost : (A \ S).Nonempty := by
    apply sdiff_nonempty.mpr
    intro le
    have inc : anchors J W x ⊆ anchors G A w := by
      intro i k
      have ia := anchors_subset_erase J W x k
      have wi := tr.sees m sel f (mem_inter.mp (le ia)).2
        (fun eq => d.outside (eq ▸ d.witness.sub (mem_of_mem_erase ia))) (d.witness.edges (mem_anchors.mp k).2)
      exact mem_anchors.mpr ⟨ia,wi⟩
    exact (by decide : ¬ 5 ≤ 3) (d.high.trans
      ((card_le_card inc).trans (o.three_old m sel sink d next)))
  have sz : 2 ≤ S.card := le_trans (by decide : 2 ≤ 4)
    (d.missing_size m sel sink next path cur f hit out)
  have sw : S ⊆ W := inter_subset_left.trans (erase_subset ..)
  have xs : x ∈ W \ S := mem_sdiff.mpr ⟨d.mem,fun k => notMem_erase x W (mem_inter.mp k).1⟩
  have same : W \ S = insert x (A \ T) := by
    ext; simp [S,A]; grind
  have two : 2 ≤ (W \ S).card := by
    rw [same,card_insert_of_notMem (fun k => notMem_erase x W (mem_sdiff.mp k).1)]
    rw [show A \ S = A \ T by ext; simp [S]] at lost
    exact Nat.succ_le_succ (card_pos.mpr lost)
  have five := five_of_no_four d.witness.critical no sw sz two
  have bd := union_subset (d.back_set m sel next path cur f) sub
  have eq : E.card = degIn J S x := card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
  have count : (cutEdges J S (A \ T) ∪ E).card = crossing J S (W \ S) := by
    rw [card_union_of_disjoint dis,card_cutEdges,eq,same,crossing,crossing,
      sum_insert (fun k => notMem_erase x W (mem_sdiff.mp k).1),add_comm]
  have lim : (exitSet G t b T).card ≤ 5 := by rwa [exitSet,card_cutEdges]
  have le := (card_le_card bd).trans lim
  change (cutEdges J S (A \ T) ∪ E).card ≤ 5 at le
  refine ⟨s,.refl,J,inferInstance,W,S,x,w,d.witness,sw,inter_subset_right,sz,two,
    by omega,?_,xs⟩
  rw [show (W \ S).erase x = A \ T by ext; simp [A,S]; grind]
  exact (eq_of_subset_of_card_le bd (lim.trans (five.trans count.ge))).symm

include m sel cur f in
theorem inner_boundary {U : Finset V} (reach : ReflTransGen (P.Move G r K b) s t)
    (no : ¬ ProperFour F T) (h : Witness G (t b) I U) (ut : U ⊆ T)
    (size : 2 ≤ (T \ U).card) (few : exits G t b U U ≤ 5) :
    P.FiveBoundary G r K s t b U := by
  classical
  obtain ⟨i,hi⟩ := h.critical.crit.nonempty
  have large : 2 ≤ U.card := le_trans (by decide : 2 ≤ 4)
    ((h.critical.min_degree hi).trans (card_le_card (filter_subset ..)))
  have five := five_of_no_four f.critical no ut large size
  have bd : cutEdges F U (T \ U) ⊆ exitSet G t b U := by
    intro e he
    obtain ⟨su,eo,adj⟩ := mem_cutEdges.mp he
    obtain ⟨et,off⟩ := mem_sdiff.mp eo
    have miss : e.1 ∉ fixed G t b := fun fix => off
      (fixed_keeps m sel cur cur .refl f h (ut su) su fix (f.sub et) (.inl et) (f.edges adj))
    exact mem_cutEdges.mpr ⟨mem_sdiff.mpr ⟨su,miss⟩,mem_sdiff.mpr ⟨f.sub et,off⟩,f.edges adj⟩
  have lim : (exitSet G t b U).card ≤ 5 := by rwa [exitSet,card_cutEdges]
  have le := (card_le_card bd).trans lim
  rw [card_cutEdges] at le
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (T \ U).card by omega)
  refine ⟨t,reach,F,inferInstance,T,U,z,z,f,ut,Subset.rfl,large,size,by omega,?_,hz⟩
  rw [← eq_of_subset_of_card_le bd (by rw [card_cutEdges]; exact lim.trans five)]
  ext e
  simp only [mem_union,mem_cutEdges,mem_erase,mem_image,mem_anchors,Prod.ext_iff]
  grind [SimpleGraph.Adj.symm]

#print axioms inner_boundary
#print axioms Offer.missing_boundary
end ThreeEdges.Support.Policy
