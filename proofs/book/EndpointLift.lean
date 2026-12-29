import FixedSupport

/-! # Three retained neighbours force an actual witness

A fixed outsider cannot replace a release on three vertices of an old
witness. With one fixed neighbour even two are impossible. With three
releasing neighbours the old group completes an eight-clique. -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation TwoExits
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t : Sides V} {b : Bool}
    {x y u w z v a : V} {K : Holds V} {T S B U N : Finset V}
    {J : SimpleGraph V} [DecidableRel J.Adj] {F : SimpleGraph V} [DecidableRel F.Adj]

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (cur : (P.chosen G r).current K s) (j : Witness G (s b) J T)
include m sel cur j

theorem three_contacts (rx : Release G (s b) x) (xt : x ∈ T)
    (nt : N ⊆ T) (n : 3 ≤ N.card) (star : ∀ i ∈ N, G.Adj x i)
    (ys : y ∈ s b) (hit : ∀ i ∈ N, G.Adj y i) : y ∈ T := by
  classical
  by_contra out
  have all (i) (hi : i ∈ N) : Release G (s b) i := by
    by_contra no
    have fix : i ∈ fixed G s b := mem_filter.mpr ⟨j.sub (nt hi),no⟩
    obtain ⟨_,_,C,k,yc,_⟩ := pendant_of_missed m cur.1.1.1 j (nt hi) fix ys (hit _ hi).symm out
    obtain ⟨l,hl,lo⟩ := exists_mem_notMem_of_card_lt_card
      (show ({i} : Finset V).card < N.card by rw [card_singleton]; omega)
    have ne := mt mem_singleton.mpr lo
    have h := mem_erase.mpr ⟨ne,nt hl⟩
    have lc := (mem_counted.mp k).2.2 _ yc _ (erase_subset_erase i j.sub h) (hit _ hl)
    exact disjoint_left.mp (j.remainder (cur.1.1.1 b).1 (m.degree_le _) (nt hi) k) lc h
  obtain ⟨A,an,sz⟩ := exists_subset_card_eq n
  have xn : x ∉ A := fun k => (star x (an k)).ne rfl
  let Q := insert x A
  let R := anchors G (s (!b)) x
  have q : Q ⊆ T := insert_subset xt (an.trans nt)
  have four : Q.card = 4 := by simp [Q,xn,sz]
  have face := rx.face m cur.1.1.1
  have dis : Disjoint Q R := ((cur.1.1.1 b).1.disj.mono_left (q.trans j.sub)).mono_right face.sub
  have cross {i k} (iq : i ∈ Q) (kr : k ∈ R) : G.Adj i k := by
    rcases mem_insert.mp iq with rfl | ia
    · exact (mem_anchors.mp kr).2
    have eq := sel.separated.common s cur b x i rx (all _ (an ia)) (star _ (an ia))
    exact (mem_anchors.mp (eq.le kr)).2
  have eight : G.IsNClique 8 (Q ∪ R) := by
    refine ⟨?_,by rw [card_union_of_disjoint dis,four,face.four.card_eq]⟩
    intro i hi k hk ne
    rcases mem_union.mp hi with p | p <;> rcases mem_union.mp hk with l | l
    · rcases mem_insert.mp p with rfl | ia
      · exact star _ (an ((mem_insert.mp l).resolve_left ne.symm))
      rcases mem_insert.mp l with rfl | ka
      · exact (star _ (an ia)).symm
      exact link m cur sel (all _ (an ia)) (all _ (an ka)) rx ne (star _ (an ia)) (star _ (an ka))
    · exact cross p l
    · exact (cross l p).symm
    exact face.four.isClique p l ne
  have outside : y ∉ Q ∪ R := fun k => disjoint_left.mp (cur.1.1.1 b).1.disj ys
    (face.sub ((mem_union.mp k).resolve_left (fun h => out (q h))))
  have inc : A ⊆ anchors G (Q ∪ R) y := fun i hi =>
    mem_anchors.mpr ⟨mem_union_left _ (mem_insert_of_mem hi),hit _ (an hi)⟩
  have le := (card_le_card inc).trans (m.childMinimal.degIn_eight_le_one _ eight y outside)
  omega

variable (sink : Sink (P.Move G r K b) s) (path : ReflTransGen (P.Move G r K b) s t)
include sink path

omit [DecidableRel F.Adj] in
/-- The changed vertices may include both ends of an edge. It suffices
that each changed vertex was releasing and retains three old neighbours. -/
theorem lift_three (crit : CriticalOn F U) (ut : U ⊆ T)
    (g : V → V) (sub : U.image g ⊆ t b)
    (edges : ∀ i ∈ U, ∀ k ∈ U, F.Adj i k → G.Adj (g i) (g k))
    (keep : ∀ i ∈ U, g i ≠ i → Release G (s b) i ∧
      ∃ N ⊆ T, 3 ≤ N.card ∧ ∀ k ∈ N, G.Adj i k ∧ G.Adj (g i) k) :
    ∃ I X, Witness G (s b) I X ∧ X ⊆ T ∧ X.card ≤ U.card ∧
      ∀ v ∈ X, v ∈ fixed G s b → v ∈ U.image g := by
  classical
  have same := fixed_eq m sel sink path
  have old {i} (hi : i ∈ U) (fi : g i ∈ fixed G t b) : g i ∈ T := by
    by_cases e : g i = i
    · rw [e]; exact ut hi
    obtain ⟨ri,N,nt,n,k⟩ := keep _ hi e
    exact three_contacts m sel cur j ri (ut hi) nt n (fun _ h => (k _ h).1)
      (mem_filter.mp (same.le fi)).1 (fun _ h => (k _ h).2)
  have bad : ¬ ColOn G (U.image g) 4 := by
    rintro ⟨c,h,k⟩
    exact crit.bad ⟨c ∘ g,fun _ hi => h _ (mem_image_of_mem g hi),
      fun i hi j hj e => k _ (mem_image_of_mem g hi) _ (mem_image_of_mem g hj)
        (edges _ hi _ hj e)⟩
  obtain ⟨Y,hY,H,le,c,_⟩ := exists_criticalOn bad
  have f : Witness G (t b) H Y := ⟨hY.trans sub,le,c⟩
  have inside : Y ∩ fixed G t b ⊆ T := by
    intro y hy
    obtain ⟨k,fy⟩ := mem_inter.mp hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (hY k)
    exact old hi fy
  obtain ⟨I,X,h,inc,n,k⟩ := fixed_descent m sel cur sink path j f inside
  exact ⟨I,X,h,inc,n.trans ((card_le_card hY).trans card_image_le),
    fun v hv vf => hY (mem_inter.mp (k (mem_inter.mpr ⟨hv,vf⟩))).1⟩

/-- Allow arbitrary simultaneous replacements for the two ends of the
artificial edge, in any later position. The rest of the core stays put. -/
theorem endpoint_lift (h : Triple J T S B w u z v a) (d : PairCore J F S U w u)
    (ru : Release G (s b) u) (fix : B ⊆ fixed G s b) (size : B.card = 4)
    (cl : CliqueOn G B) (g : V → V) (sub : U.image g ⊆ t b)
    (edges : ∀ i ∈ U, ∀ k ∈ U, F.Adj i k → G.Adj (g i) (g k))
    (stay : ∀ i ∈ U, i ≠ w → i ≠ u → g i = i) :
    ∃ I X, Witness G (s b) I X ∧ X ⊆ insert w S ∧ X.card + 4 ≤ T.card := by
  classical
  have ut := d.sub.trans h.st
  have rw := release_high m cur j (show HighAt J T w from ⟨h.wt,h.high⟩)
  have keep (i) (hi : i ∈ U) (diff : g i ≠ i) : Release G (s b) i ∧
      ∃ N ⊆ T, 3 ≤ N.card ∧ ∀ k ∈ N, G.Adj i k ∧ G.Adj (g i) k := by
    have endpt : i = w ∨ i = u := or_iff_not_imp_left.mpr fun iw =>
      by_contra fun iu => diff (stay i hi iw iu)
    have step {l} (e : i = w ∧ l = u ∨ i = u ∧ l = w) :
        ∃ N ⊆ T, 3 ≤ N.card ∧ ∀ k ∈ N, G.Adj i k ∧ G.Adj (g i) k := by
      refine ⟨(anchors F U i).erase l,(erase_subset ..).trans ((filter_subset ..).trans ut),?_,?_⟩
      · have n : 4 ≤ (anchors F U i).card := d.crit.min_degree hi
        exact le_trans (by omega : 3 ≤ (anchors F U i).card - 1) (pred_card_le_card_erase ..)
      intro k hk
      obtain ⟨kl,hk⟩ := mem_erase.mp hk
      obtain ⟨ku,ik⟩ := mem_anchors.mp hk
      have iw := ik.ne.symm
      have kw : k ≠ w := by grind
      have ku' : k ≠ u := by grind
      have old := (d.edges _ hi _ ku ik).resolve_right (by tauto)
      have hit := edges _ hi _ ku ik
      rw [stay k ku kw ku'] at hit
      exact ⟨j.edges old,hit⟩
    rcases endpt with e | e
    · exact ⟨e.symm ▸ rw,step (.inl ⟨e,rfl⟩)⟩
    exact ⟨e.symm ▸ ru,step (.inr ⟨e,rfl⟩)⟩
  obtain ⟨I,X,i,xt,n,fixedImage⟩ := lift_three m sel cur j sink path d.crit ut g sub edges keep
  have sep := disjoint_insert_left.mpr ⟨h.wb,h.dis⟩
  have dis : Disjoint B X := by
    by_contra no
    have all := four_closed m cur i fix size cl no
    have inc : B ⊆ {g w,g u} := by
      intro y yb
      obtain ⟨k,ku,rfl⟩ := mem_image.mp (fixedImage y (all yb) (fix yb))
      by_cases kw : k = w
      · simp [kw]
      by_cases ki : k = u
      · simp [ki]
      rw [stay _ ku kw ki] at yb
      exact (disjoint_left.mp sep (d.sub ku) yb).elim
    have := (card_le_card inc).trans card_le_two
    omega
  refine ⟨I,X,i,?_,?_⟩
  · exact fun y hy => (mem_union.mp (h.all.le (xt hy))).resolve_right (disjoint_right.mp dis hy)
  rw [h.all,card_union_of_disjoint sep,size]
  exact Nat.add_le_add (n.trans (card_le_card d.sub)) le_rfl

omit sel sink path in
theorem colour_inside (h : Triple J T S B w u z v a) (paint : ColOn G S 4) :
    ColOn G (T \ B) 4 := by
  classical
  have st : S ⊆ T := (subset_insert ..).trans h.st
  have le : anchors G S w ⊆ anchors J S w := by
    intro i hi
    obtain ⟨is',wi⟩ := mem_anchors.mp hi
    exact mem_anchors.mpr ⟨is',high_edge m cur j ⟨h.wt,h.high⟩ (j.sub (st is')) wi⟩
  obtain ⟨c,bound,valid⟩ := paint
  have n := card_image_le (s := anchors G S w) (f := c)
  have three : (anchors J S w).card = 3 := h.side.three
  obtain ⟨i,hi,out⟩ := exists_mem_notMem_of_card_lt_card
    (show ((anchors G S w).image c).card < (range 4).card by
      rw [card_range]; have := card_le_card le; omega)
  have col := Paint.extend (show FourOn G S c from ⟨bound,valid⟩) h.ws (mem_range.mp hi)
    (fun k ks wk e => out (mem_image.mpr ⟨k,mem_anchors.mpr ⟨ks,wk⟩,e⟩))
  have eq : T \ B = insert w S := by
    rw [h.all,union_sdiff_cancel_right (disjoint_insert_left.mpr ⟨h.wb,h.dis⟩)]
  rw [eq]
  exact ⟨_,col.bound,col.valid⟩

/-- In the immediate case S is contained in the colourable remainder.
Even changing both ends simultaneously can never realise the core. -/
theorem no_endpoint_repair (h : Triple J T S B w u z v a) (d : PairCore J F S U w u)
    (ru : Release G (s b) u) (fix : B ⊆ fixed G s b) (size : B.card = 4)
    (cl : CliqueOn G B) (paint : ColOn G S 4)
    (g : V → V) (sub : U.image g ⊆ t b)
    (stay : ∀ i ∈ U, i ≠ w → i ≠ u → g i = i) :
    ∃ i ∈ U, ∃ k ∈ U, F.Adj i k ∧ ¬ G.Adj (g i) (g k) := by
  classical
  by_contra! edges
  obtain ⟨I,X,f,inc,_⟩ := endpoint_lift m sel cur j sink path h d ru fix size cl g sub edges stay
  have tail : insert w S ⊆ T \ B := fun i hi => mem_sdiff.mpr
    ⟨h.st hi,disjoint_left.mp (disjoint_insert_left.mpr ⟨h.wb,h.dis⟩) hi⟩
  exact f.critical.bad (colOn_of_subgraph (colour_inside m cur j h paint)
    (inc.trans tail) (fun _ _ _ _ e => f.edges e))

#print axioms three_contacts
#print axioms endpoint_lift
#print axioms no_endpoint_repair
end ThreeEdges.Support.Policy
