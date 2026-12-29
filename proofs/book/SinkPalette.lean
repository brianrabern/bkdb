import BlankRow

/-! # A single Hall shortage throughout the sink -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Palette Relation
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t : Sides V} {b : Bool}
    {K : Holds V} {Y R I Z F S W : Finset V} {w : V} {c : V → ℕ}

omit [Fintype V] in
/-- The same colours work for every selection larger than the
stationary clique, including selections that are not legal moves. -/
theorem FixedRow.short (f : FixedRow G R I Z F) (pc : Paint G (R ∪ Z) 4 c) :
    ∃ H : Finset ℕ, H ⊆ range 4 ∧ H.card ≤ R.card ∧ R.card ≤ H.card + 1 ∧
      ∀ A ⊆ R ∪ I, R.card < A.card →
        ∃ S ⊆ A, H.card < S.card ∧ ∀ v ∈ S, available G F 4 v c ⊆ H := by
  obtain ⟨T,tr,lo,k,_⟩ := f.toAlternatives.block pc
  have inj : Set.InjOn c ↑T := by
    intro v h u g e
    exact by_contra fun ne => pc.2 v (mem_union_left _ (tr h)) u (mem_union_left _ (tr g))
      (f.clique v (mem_union_left _ (tr h)) u (mem_union_left _ (tr g)) ne) e
  have size := card_image_of_injOn inj
  refine ⟨T.image c,?_,size.le.trans (card_le_card tr),by omega,?_⟩
  · intro a h
    obtain ⟨v,tv,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (pc.1 _ (mem_union_left _ (tr tv)))
  intro A sub big
  refine ⟨A ∩ (T ∪ I),inter_subset_left,?_,?_⟩
  · have rest : A \ (T ∪ I) ⊆ R \ T := by
      intro v h
      obtain ⟨a,b⟩ := mem_sdiff.mp h
      exact mem_sdiff.mpr ⟨(mem_union.mp (sub a)).resolve_right
        (fun j => b (mem_union_right _ j)),fun j => b (mem_union_left _ j)⟩
    have := card_le_card rest
    have := card_sdiff_add_card_inter A (T ∪ I)
    have := card_sdiff_add_card_eq_card tr
    omega
  intro v h
  have eq : available G F 4 v c = available G Z 4 v c := by
    unfold available
    rw [f.contacts v (sub (mem_inter.mp h).1)]
  rw [eq]
  exact k _ (mem_inter.mp h).2

/-- A clique with more vertices than colours available against F. -/
structure ShortClique (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset V)
    (c : V → ℕ) (H : Finset ℕ) (S : Finset V) : Prop where
  clique : CliqueOn G S
  short : H.card < S.card
  lists : ∀ v ∈ S, available G F 4 v c ⊆ H

omit [Fintype V] in
/-- To colour the clique, at least one colour outside H has to move
on the fixed neighbourhood of a member of the clique. -/
theorem ShortClique.change {H : Finset ℕ} {d : V → ℕ}
    (h : ShortClique G F c H S) (paint : Paint G (S ∪ F) 4 d) :
    ∃ v ∈ S, d v ∉ H ∧ ∃ z ∈ F, G.Adj v z ∧ c z = d v ∧ d z ≠ c z := by
  have inj : Set.InjOn d ↑S := by
    intro v hv u hu e
    exact by_contra fun ne => paint.2 v (mem_union_left _ hv) u (mem_union_left _ hu)
      (h.clique v hv u hu ne) e
  have no : ¬ S.image d ⊆ H := fun sub =>
    h.short.not_ge ((card_image_of_injOn inj).symm.le.trans (card_le_card sub))
  obtain ⟨i,hit,off⟩ := not_subset.mp no
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hit
  have seen : d v ∈ (anchors G F v).image c := by
    by_contra miss
    exact off (h.lists _ hv (mem_sdiff.mpr
      ⟨mem_range.mpr (paint.1 _ (mem_union_left _ hv)),miss⟩))
  obtain ⟨z,k,eq⟩ := mem_image.mp seen
  obtain ⟨zf,e⟩ := mem_anchors.mp k
  exact ⟨v,hv,off,z,zf,e,eq,fun same => paint.2 v (mem_union_left _ hv) z
    (mem_union_right _ zf) e (same.trans eq).symm⟩

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (p : P.BestPaint G r K s b Y) (pack : Packed G (s b) (s b \ Y))
    (o : P.Offer G r K s b w W) (blank : o.high ∈ s b \ Y)
include m sel p pack o blank

/-- At a blank admitting an offer, a single palette H is short at
*every* reachable position. We need not follow any critical witness. -/
theorem Offer.throughout (pc : Paint G Y 4 c) :
    let D := releaseGroup G (s b) o.high
    ∃ H : Finset ℕ, H ⊆ range 4 ∧ H.card < D.card ∧ D.card ≤ H.card + 2 ∧
      ∀ t, ReflTransGen (P.Move G r K b) s t →
        ∃ S ⊆ t b \ fixed G s b, S ⊆ D ∪ anchors G (s (!b)) o.high ∧
          ShortClique G (fixed G s b) c H S := by
  classical
  intro D
  let x := o.high
  let Q := anchors G (s (!b)) x
  let R := D.erase x
  let I := insert x (Q.filter fun i => P.Move G r K b s (exchange s b x i))
  have rx := p.release blank m sel
  have xd : x ∈ D := mem_filter.mpr ⟨rx.1,rx,.inl rfl⟩
  have ds : D ⊆ s b := filter_subset ..
  have row : Row G (s b) D x := fun _ k => (mem_filter.mp k).2
  have ri : o.row ⊆ D := by
    intro v h
    have vh := o.ready.here h
    have vu := mem_union_left o.pool h
    exact mem_filter.mpr ⟨vh,o.ready.domain.release _ vu vh,or_iff_not_imp_left.mpr fun ne =>
      o.ready.domain.adjacent sel (mem_union_left _ o.hrow) vu (Ne.symm ne)⟩
  have ready : ∃ U, P.Ready G r K s b D (carrier G Q) U := by
    rcases sel.classify m p.cur o.j xd row xd (ri o.mrow) o.ne o.first o.second with bad|ok
    · obtain ⟨i,j,e,_⟩ := bad
      have le := o.size.trans (card_le_card ri)
      exact ((show D.card ≤ 2 by rw [e]; exact card_le_two).not_gt le).elim
    exact ok
  obtain ⟨U,a⟩ := ready
  have eligible : I ⊆ insert x Q := insert_subset_insert _ (filter_subset ..)
  have bad (i) (h : i ∈ I) : ¬ ColOn G (insert i Y) 4 := by
    rcases mem_insert.mp h with rfl|k
    · exact p.original blank
    obtain ⟨iq,move⟩ := mem_filter.mp k
    exact p.swap blank (Finset.disjoint_right.mp (p.cur.1.1.1 b).1.disj (mem_anchors.mp iq).1) move
  obtain ⟨cov,f⟩ := pack.row m sel p blank (R := R) rfl (mem_insert_self ..) eligible bad
  obtain ⟨H,sub,small,large,all⟩ := f.short (c := c) (by rwa [cov])
  have num : R.card + 1 = D.card := card_erase_add_one xd
  refine ⟨H,sub,by omega,by omega,?_⟩
  intro t path
  obtain ⟨L,ext,d,count⟩ := a.domain.follow m sel path
  have back := d.along m sel (p.sink _ path)
  have xl := ext (mem_union_left U xd)
  have cap : R.card < (L ∩ t b).card := by
    have le := card_le_card (subset_inter (subset_union_left (s₂ := U)) ds)
    omega
  have members : L ⊆ R ∪ I := by
    intro i h
    by_cases e : i = x
    · exact mem_union_right _ (mem_insert.mpr (.inl e))
    rcases (p.cur.1.1.1 b).2 i with here|away
    · exact mem_union_left _ (mem_erase.mpr ⟨e,mem_filter.mpr
        ⟨here,back.release _ h here,.inr (back.adjacent sel xl h (Ne.symm e))⟩⟩)
    have tr := back.trial m sel xl rx.1 h away
    exact mem_union_right _ (mem_insert_of_mem (mem_filter.mpr ⟨tr.hit,
      back.exchange_high m sel xl h away o.j o.first.1 o.first.2.ge
        (o.move_data m sel).1.mate o.safe⟩))
  obtain ⟨S,ss,lt,lists⟩ := all _ (inter_subset_left.trans members) cap
  refine ⟨S,?_,ss.trans (inter_subset_left.trans (members.trans ?_)),
    fun _ h _ k => f.clique _ (members (mem_inter.mp (ss h)).1) _
      (members (mem_inter.mp (ss k)).1),lt,lists⟩
  · intro v h
    obtain ⟨l,vt⟩ := mem_inter.mp (ss h)
    exact mem_sdiff.mpr ⟨vt,fun fix =>
      (mem_filter.mp ((fixed_eq m sel p.sink path).ge fix)).2 (d.release _ l vt)⟩
  exact union_subset ((erase_subset ..).trans subset_union_left)
    (eligible.trans (insert_subset (mem_union_left _ xd) subset_union_right))

#print axioms Offer.throughout
#print axioms ShortClique.change
end ThreeEdges.Support.Policy
