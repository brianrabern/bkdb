import FirstContact

/-! # With at most two exits, every replacement uses exactly the same edges -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation TwoExits
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t : Sides V} {b : Bool}
    {x w : V} {J F : SimpleGraph V} [DecidableRel J.Adj]
    [DecidableRel F.Adj] {W T B S : Finset V} {K : Holds V}

section
variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (cur : (P.chosen G r).current K t) (f : Witness G (t b) F T)
include m sel cur f in
/-- A proper uncolourable piece of a witness contains a witness with
at least four actual exits. -/
theorem inside_four (sub : B ⊂ T) (bad : ¬ ColOn G B 4) :
    ∃ I Y, Witness G (t b) I Y ∧ Y ⊆ B ∧ 4 ≤ exits G t b Y Y := by
  classical
  obtain ⟨Y,yb,I,le,k,_⟩ := exists_criticalOn bad
  have yt := yb.trans sub.1
  have j : Witness G (t b) I Y := ⟨yt.trans f.sub,le,k⟩
  have cut := f.critical.cut_sdiff (Finset.ssubset_of_subset_of_ssubset yb sub) k.crit.nonempty
  refine ⟨I,Y,j,yb,cut.trans ?_⟩
  unfold exits
  rw [← card_cutEdges,← card_cutEdges]
  apply card_le_card
  intro e he
  obtain ⟨sy,eo,adj⟩ := mem_cutEdges.mp he
  obtain ⟨et,off⟩ := mem_sdiff.mp eo
  have no : e.1 ∉ fixed G t b := fun fix => off
    (fixed_keeps m sel cur cur .refl f j (yt sy) sy fix (f.sub et) (.inl et) (f.edges adj))
  exact mem_cutEdges.mpr ⟨mem_sdiff.mpr ⟨sy,no⟩,mem_sdiff.mpr ⟨f.sub et,off⟩,f.edges adj⟩

end

omit [Fintype V] in
theorem exits_add (sub : S ⊆ T) (part : B ⊆ T) (dis : Disjoint S B) :
    exits G t b T S + exits G t b T B ≤ exits G t b T T := by
  have eq : (S ∪ B) \ fixed G t b = (S \ fixed G t b) ∪ (B \ fixed G t b) := by
    ext i; simp; tauto
  unfold exits
  rw [crossing_comm G (S \ _),crossing_comm G (B \ _),crossing_comm G (T \ _)]
  unfold crossing
  rw [← sum_union (dis.mono sdiff_subset sdiff_subset),← eq]
  exact sum_le_sum_of_subset_of_nonneg (sdiff_subset_sdiff (union_subset sub part) Subset.rfl)
    (fun _ _ _ => Nat.zero_le _)

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s)
    (d : P.Departure G r K s b x w J W)
    (next : (P.chosen G r).current K (exchange s b x w))
    (path : ReflTransGen (P.MoveAvoiding G r K b (W.erase x)) (exchange s b x w) t)
    (cur : (P.chosen G r).current K t) (f : Witness G (t b) F T)
section
variable (o : P.Offer G r K s b w W) (touch : (W.erase x ∩ T).Nonempty)
    (col : ColOn G (W.erase x) 4) (few : exits G s b W W ≤ 2)
include m sel sink o d next path cur f touch col few

theorem Offer.tight_contact :
    let S := W.erase x ∩ T
    let B := (T \ W.erase x).erase w
    w ∈ T ∧ T.erase w = S ∪ B ∧ Disjoint S B ∧ B.Nonempty ∧ crossing F S B = 2 ∧
      cutEdges F S B = exitSet G s b W := by
  classical
  intro S B
  have sub : cutEdges F S B ⊆ exitSet G s b W := by
    intro e he
    obtain ⟨es,eb,ij⟩ := mem_cutEdges.mp he
    exact (d.cut_sub m sel sink next path cur f).1 (mem_cutEdges.mpr ⟨es,eb,f.edges ij⟩)
  have bound : (exitSet G s b W).card ≤ 2 := by rwa [exitSet,card_cutEdges]
  have cap : crossing F S B ≤ 2 := by
    rw [← card_cutEdges]
    exact (card_le_card sub).trans bound
  have far : w ∉ W.erase x := fun k => o.away (d.witness.sub (mem_of_mem_erase k))
  have ws : w ∉ S := fun k => far (mem_inter.mp k).1
  have st : S ⊆ T := inter_subset_right
  have eq : T \ S = T \ W.erase x := by ext i; simp [S]; tauto
  have wt : w ∈ T := by
    by_contra no
    have proper : S ⊂ T := ⟨st,fun le => f.critical.bad
      (colOn_of_subgraph col (le.trans inter_subset_left) (fun _ _ _ _ e => f.edges e))⟩
    have low := f.critical.cut_sdiff proper touch
    have same : B = T \ S := by
      rw [eq]; exact erase_eq_of_notMem (fun k => no (mem_sdiff.mp k).1)
    rw [same] at cap
    omega
  have cov : T.erase w = S ∪ B := by
    unfold B
    rw [← eq]
    ext i
    have incl := fun h : i ∈ S => st h
    have diff := fun h : i ∈ S => (show i ≠ w from fun e => ws (e ▸ h))
    simp only [mem_erase,mem_union,mem_sdiff]
    tauto
  have dis : Disjoint S B := by
    unfold B
    rw [← eq]
    exact disjoint_sdiff.mono_right (erase_subset ..)
  have pos : B.Nonempty := by
    by_contra! no
    let X := exchange s b x w b
    have base : W.erase x ⊆ X := by
      intro i k
      simp [X,exchange,(mem_erase.mp k).1,d.witness.sub (mem_of_mem_erase k)]
    let C := fixed G s b \ W
    have cs : C ⊆ X := by
      intro i k
      obtain ⟨ifx,io⟩ := mem_sdiff.mp k
      have ne : i ≠ x := fun eq => io (eq.symm ▸ d.mem)
      simp [X,exchange,ne,(mem_filter.mp ifx).1]
    have apart : Disjoint (W.erase x) C := disjoint_sdiff.mono_left (erase_subset ..)
    have le := degIn_mono (G := G) (union_subset base cs) w
    have rw := (d.enters m next).1
    have five : degIn G X w = 5 := ((next.1.1.1 b).1.opposite (m.degree_le _) rw.1 rw.2).1
    rw [degIn_union apart,five] at le
    have inc : anchors F T w ⊆ anchors G (W.erase x) w := by
      intro i k
      obtain ⟨it,wi⟩ := mem_anchors.mp k
      refine mem_anchors.mpr ⟨?_,f.edges wi⟩
      have h := cov.le (mem_erase.mpr ⟨wi.ne.symm,it⟩)
      rw [no,union_empty] at h
      exact (mem_inter.mp h).1
    have four : 4 ≤ degIn G (W.erase x) w := (f.critical.min_degree wt).trans (card_le_card inc)
    have two : 2 ≤ degIn G C w := o.two_outside m sel
    omega
  have lo := f.critical.erase_cut wt (capJ m cur f w wt) cov dis touch pos
  exact ⟨wt,cov,dis,pos,le_antisymm cap lo,eq_of_subset_of_card_le sub
    (bound.trans (by rw [card_cutEdges]; exact lo))⟩

end

include m sel sink d next path cur f

omit f in
theorem Departure.reverse_at : P.Trial G r K t b w x := by
  classical
  have reach := d.return_path next path
  obtain ⟨out,here,_⟩ := d.still_out m sel next path
  have step : P.Move G r K b s (exchange s b x w) := ⟨J,_,W,x,w,d,rfl,next⟩
  obtain ⟨D,dom⟩ := moved_domain sel m sink (.single step) (d.source m).1
    (by simp [exchange,(mem_anchors.mp d.hit).2.ne])
  have tr : P.Trial G r K s b x w := ⟨d.cur,d.source m,d.movable,d.hit,next⟩
  have now := (dom.enlarge m sel tr (mem_singleton_self _)).along m sel reach
  exact now.trial m sel (mem_insert_self ..) here
    (mem_insert_of_mem (mem_singleton_self _)) (((cur.1.1.1 b).2 x).resolve_left out)

omit sink in
theorem Departure.back_set :
    cutEdges J (W.erase x ∩ T) (W.erase x \ T) ⊆ exitSet G t b T := by
  classical
  have reach := d.return_path next path
  have stay := (d.still_out m sel next path).2.2
  intro e he
  obtain ⟨es,eo,adj⟩ := mem_cutEdges.mp he
  obtain ⟨j,off⟩ := mem_sdiff.mp eo
  obtain ⟨ia,it⟩ := mem_inter.mp es
  have ne : e.1 ∉ fixed G t b := fun fix => off
    (fixed_keeps m sel d.cur cur reach d.witness f (mem_of_mem_erase ia) it fix
      (stay j) (.inl (mem_of_mem_erase j)) (d.witness.edges adj))
  exact mem_cutEdges.mpr ⟨mem_sdiff.mpr ⟨it,ne⟩,mem_sdiff.mpr ⟨stay j,off⟩,d.witness.edges adj⟩

/-- It suffices to bound the host contacts of the replacement in the
old remainder. There is no upper bound on the size of either cut. -/
theorem Departure.old_cut (wt : w ∈ T) (left : (W.erase x ∩ T).Nonempty)
    (small : degIn G (W.erase x ∩ T) w ≤ 3) : 2 ≤ crossing J (W.erase x ∩ T) (W.erase x \ T) := by
  classical
  have back := d.reverse_at m sel sink next path cur
  have ws : w ∉ W.erase x ∩ T := fun k => d.outside
    (d.witness.sub (mem_of_mem_erase (mem_inter.mp k).1))
  have lost : (W.erase x \ T).Nonempty := by
    by_contra! no
    have sub : W.erase x ⊆ T := sdiff_eq_empty_iff_subset.mp no
    have inc : anchors J W x ⊆ anchors G (W.erase x ∩ T) w := by
      intro i k
      have ia := anchors_subset_erase J W x k
      have wi := back.sees m sel f (sub ia) (fun eq => ws
        (mem_inter.mpr ⟨eq ▸ ia,wt⟩)) (d.witness.edges (mem_anchors.mp k).2)
      exact mem_anchors.mpr ⟨mem_inter.mpr ⟨ia,sub ia⟩,wi⟩
    have five : 5 ≤ degIn G (W.erase x ∩ T) w := d.high.trans (card_le_card inc)
    omega
  have split : W.erase x = W.erase x ∩ T ∪ (W.erase x \ T) := by rw [union_comm,sdiff_union_inter]
  have old := d.witness.critical.erase_cut d.mem
    (capJ m d.cur d.witness _ d.mem) split (disjoint_sdiff.mono_left inter_subset_right) left lost
  exact old

theorem Departure.back_of_small (wt : w ∈ T) (left : (W.erase x ∩ T).Nonempty)
    (small : degIn G (W.erase x ∩ T) w ≤ 3) : 2 ≤ exits G t b T (W.erase x ∩ T) := by
  have old := d.old_cut m sel sink next path cur f wt left small
  unfold exits
  apply old.trans
  rw [← card_cutEdges,← card_cutEdges]
  apply card_le_card
  intro e he
  obtain ⟨h1,h2,h3⟩ := mem_cutEdges.mp (d.back_set m sel next path cur f he)
  exact mem_cutEdges.mpr ⟨mem_sdiff.mpr ⟨(mem_cutEdges.mp he).1,(mem_sdiff.mp h1).2⟩,h2,h3⟩

/-- The lost shore of the first witness gives two exits from S in the
returning position. No assumption about how many lows there are. -/
theorem Departure.back_exits (wt : w ∈ T) (cov : T.erase w = (W.erase x ∩ T) ∪ B)
    (dis : Disjoint (W.erase x ∩ T) B) (left : (W.erase x ∩ T).Nonempty)
    (right : B.Nonempty) (cut : crossing F (W.erase x ∩ T) B = 2) : 2 ≤ exits G t b T (W.erase x ∩ T) := by
  have rigid := ThreeEdges.TwoExits.rigid f.critical cov wt dis left right cut (capJ m cur f _ wt)
  apply d.back_of_small m sel sink next path cur f wt left
  have le : anchors G (W.erase x ∩ T) w ⊆ anchors F (W.erase x ∩ T) w := by
    intro i hi
    obtain ⟨it,e⟩ := mem_anchors.mp hi
    exact mem_anchors.mpr ⟨it,high_edge m cur f ⟨wt,rigid.1⟩ (f.sub (mem_inter.mp it).2) e⟩
  apply (card_le_card le).trans
  change degIn F (W.erase x ∩ T) w ≤ 3
  rcases rigid.2 with k|k
  · exact k.three.le
  · have := k.two; omega

#print axioms Departure.back_exits
end ThreeEdges.Support.Policy
