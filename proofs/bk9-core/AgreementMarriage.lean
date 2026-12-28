import AgreementOwners

/-! Hall's condition on the cliques that can participate at mixed
low vertices. No compatibility between the choices is assumed. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S R W D A : Finset V} {x y z i u v : V} {c : V → ℕ}

open Static Triples Reopen.Door.Clear.Tri.Signed

def Offer (G : SimpleGraph V) [DecidableRel G.Adj] (S D Q : Finset V) :=
  ∃ i ∈ D, ∃ B ⊆ anchors G (highs G S) i, B.card = 3 ∧ Mixed (cloud G S) B ∧
    ∃ x ∈ B, cloud G S x = Q

noncomputable def offers (G : SimpleGraph V) [DecidableRel G.Adj] (S D : Finset V) :=
  (univ : Finset (Finset V)).filter (Offer G S D)

omit [Fintype V] [DecidableEq V] in
theorem home (m : x ∈ highs G S) : x ∈ cloud G S x :=
  mem_filter.mpr ⟨m,.inl rfl⟩

omit [Fintype V] in
theorem Least.nearby (h : Least G S) (m : x ∈ highs G S) (n : y ∈ highs G S) (d : x ≠ y) :
    cloud G S x = cloud G S y ↔ G.Adj x y := by
  refine ⟨fun e => ?_,fun e => cloud_eq h.frame m (mem_filter.mpr ⟨n,.inr e⟩)⟩
  have k := home n
  rw [← e] at k
  exact (mem_filter.mp k).2.resolve_left d

omit [Fintype V] in
theorem Least.safeRow (h : Least G S) (l : i ∈ lowPart G 4 S)
    {B C : Finset V} (a : B ⊆ anchors G (highs G S) i) (card : B.card = 3)
    (s : C ⊆ highs G S) (size : C.card = 3) : ¬Clash (cloud G S) B C := by
  rintro ⟨t,m,n,Q,_,b,d,only⟩
  let P := B.erase t ∪ C.erase t
  have dis : Disjoint (B.erase t) (C.erase t) := by
    apply Finset.disjoint_left.mpr
    intro x u v
    exact (mem_erase.mp u).1 (only _ (mem_erase.mp u).2 (mem_erase.mp v).2)
  have four : P.card = 4 := by
    unfold P
    rw [card_union_of_disjoint dis,card_erase_of_mem m,card_erase_of_mem n,card,size]
  have sub : P ⊆ highs G S := union_subset ((erase_subset ..).trans
    (a.trans (filter_subset ..))) ((erase_subset ..).trans s)
  have eq (z) (k : z ∈ P) : cloud G S z = Q := by
    rcases mem_union.mp k with o|o
    · exact b z (mem_erase.mp o).2 (mem_erase.mp o).1
    exact d z (mem_erase.mp o).2 (mem_erase.mp o).1
  have cl : CliqueOn G P := fun _ r _ w ne =>
    (h.nearby (sub r) (sub w) ne).mp ((eq _ r).trans (eq _ w).symm)
  have outside : i ∉ P := fun v => Finset.disjoint_left.mp h.parts.1 l (sub v)
  have single := h.frame.single (fun _ u => mem_filter.mp (sub u)) four cl
    i (mem_filter.mp l).1 outside
  have le : #(B.erase t) ≤ 1 := card_le_one.mpr fun x u y v =>
    single x (mem_union_left _ u) y (mem_union_left _ v)
      (mem_anchors.mp (a (mem_erase.mp u).2)).2 (mem_anchors.mp (a (mem_erase.mp v).2)).2
  rw [card_erase_of_mem m,card] at le
  omega

omit [Fintype V] in
theorem Least.outsideHigh (h : Least G S) : S \ lowPart G 4 S = highs G S := by
  let L := lowPart G 4 S
  ext v
  have cov : v ∈ S ↔ v ∈ L ∨ v ∈ highs G S := by
    exact (congrArg (fun T : Finset V => v ∈ T) h.parts.2.symm).to_iff.trans mem_union
  rw [mem_sdiff,cov]
  exact ⟨fun u => u.1.resolve_left u.2,fun v => ⟨.inr v,fun m => Finset.disjoint_left.mp h.parts.1 m v⟩⟩

def Repeated (G : SimpleGraph V) [DecidableRel G.Adj] (S D : Finset V) (c : V → ℕ) :=
  ∃ i ∈ D, ¬ Set.InjOn c ↑(anchors G (highs G S) i)

theorem Least.finishRows (h : Least G S) (hc : Proper (cloud G S) (highs G S) c)
    (all : ∀ D ∈ components G (lowPart G 4 S), Repeated G S D c) : False := by
  let L := lowPart G 4 S
  have sub : L ⊆ S := filter_subset ..
  have lo (i) (l : i ∈ L) := (mem_filter.mp l).2.le
  have proper : FourOn G (S \ L) c := by
    rw [h.outsideHigh]
    exact ⟨hc.1,fun _ m _ n e k =>
      e.ne (hc.2 _ m _ n ((h.nearby m n e.ne).mpr e) k)⟩
  have finish : ListCol G L (residual G S L c) := by
    apply byRegion
    intro D n
    obtain ⟨i,m,k⟩ := all D n
    by_contra no
    have u := (district sub lo n).2.inj no m
    rw [h.outsideHigh] at u
    exact k u
  obtain ⟨d,k,_⟩ := restore proper finish
  exact h.crit.bad ⟨d,k.bound,k.valid⟩

variable {R : Finset (Finset V)}

theorem Least.arrange (h : Least G S) (inside : R ⊆ components G (lowPart G 4 S))
    (hall : ∀ J ⊆ R, J.card ≤ (J.biUnion (offers G S)).card) :
    ∃ c, Proper (cloud G S) (highs G S) c ∧
      ∀ d, (∀ x ∈ highs G S, cloud G S x ∈ R.biUnion (offers G S) → d x = c x) →
        ∀ D ∈ R, Repeated G S D d := by
  let L := lowPart G 4 S
  have sub : L ⊆ S := filter_subset ..
  have lo (i) (l : i ∈ L) := (mem_filter.mp l).2.le
  obtain ⟨t,l,_⟩ := h.fork
  obtain ⟨c,bc,vc⟩ := h.crit.colour_proper (sdiff_ssubset sub ⟨t,l⟩)
  rw [h.outsideHigh] at bc vc
  have base : Proper (cloud G S) (highs G S) c := by
    refine ⟨bc,?_⟩
    intro x m y n e same
    by_contra d
    exact vc _ m _ n ((h.nearby m n d).mp e) same
  let opt := fun z : ↥R => offers G S z.val
  have count (J : Finset ↥R) : J.card ≤ (J.biUnion opt).card := by
    have inc : J.image Subtype.val ⊆ R := image_subset_iff.mpr fun z _ => z.property
    have le := hall _ inc
    rw [card_image_of_injective _ Subtype.val_injective,image_biUnion] at le
    exact le
  obtain ⟨f,inj,pick⟩ := (all_card_le_biUnion_card_iff_exists_injective opt).mp count
  let P := univ.image f
  have findQ (Q) (n : Q ∈ P) :
      ∃ B, B.card = 3 ∧ Mixed (cloud G S) B ∧ (∃ x ∈ B, cloud G S x = Q) ∧
        ∃ i ∈ L, B ⊆ anchors G (highs G S) i ∧ ∀ z : ↥R, f z = Q → i ∈ z.val := by
    obtain ⟨z,_,rfl⟩ := mem_image.mp n
    obtain ⟨i,m,B,a,k,g,e⟩ := (mem_filter.mp (pick z)).2
    exact ⟨B,k,g,e,i,(district sub lo (inside z.property)).2.inside m,a,fun w d => (inj d).symm ▸ m⟩
  choose! r sz mix own tag using findQ
  have inc : ∀ Q ∈ P, r Q ⊆ highs G S := by
    intro Q n
    obtain ⟨_,_,u,_⟩ := tag Q n
    exact u.trans (filter_subset ..)
  have sys : Triples.System (cloud G S) (highs G S) P r := by
    refine ⟨inc,sz,own,mix,?_⟩
    intro Q m B n _
    obtain ⟨_,a,b,_⟩ := tag Q m
    exact h.safeRow a b (sz Q m) (inc B n) (sz B n)
  obtain ⟨g,hg,sol⟩ := sys.solve base
  refine ⟨g,hg,?_⟩
  intro d same D n
  let z : ↥R := ⟨D,n⟩
  have k : f z ∈ P := mem_image_of_mem f (mem_univ _)
  obtain ⟨i,_,a,b⟩ := tag _ k
  refine ⟨i,b z rfl,fun inj => sol _ k ?_⟩
  have keep {x} (m : x ∈ r (f z)) : d x = g x := by
    apply same x (inc _ k m)
    exact mem_biUnion.mpr ⟨D,n,mem_filter.mpr ⟨mem_univ _,
      i,b z rfl,r (f z),a,sz _ k,mix _ k,x,m,rfl⟩⟩
  exact fun _ m _ v e => inj (a m) (a v) ((keep m).trans (e.trans (keep v).symm))

theorem Least.shortage (h : Least G S) :
    ∃ J ⊆ components G (lowPart G 4 S), (J.biUnion (offers G S)).card < J.card := by
  by_contra! hall
  obtain ⟨c,g,k⟩ := h.arrange Subset.rfl hall
  exact h.finishRows g (k c (fun _ _ _ => rfl))

theorem Least.escape (h : Least G S)
    (rest : R = (components G (lowPart G 4 S)).erase D)
    (hall : ∀ J ⊆ R, J.card ≤ (J.biUnion (offers G S)).card)
    (a : Request G (highs G S) D x y) : cloud G S x ∈ R.biUnion (offers G S) := by
  by_contra out
  subst R
  obtain ⟨c,g,k⟩ := h.arrange (erase_subset ..) hall
  have e : cloud G S y ≠ cloud G S x := by
    intro l
    have ne : x ≠ y := by rintro rfl; exact a.sep .refl
    exact a.sep (.single ⟨(h.nearby a.l a.r ne).mp l.symm,a.r⟩)
  apply h.finishRows (move g a.l (g.1 _ a.r))
  intro B n
  by_cases eq : B = D
  · subst B
    obtain ⟨j,s,u,v⟩ := a.row
    exact ⟨j,s,fun inj => a.sep (by
      rw [inj (mem_anchors.mpr ⟨a.l,u⟩) (mem_anchors.mpr ⟨a.r,v⟩) (by simp [shiftAt,e])])⟩
  refine k _ ?_ B (mem_erase.mpr ⟨eq,n⟩)
  intro j _ p
  have d : cloud G S j ≠ cloud G S x := fun t => out (t ▸ p)
  simp [shiftAt,d]


theorem offersTwo (m : (offers G S D).Nonempty) : 2 ≤ (offers G S D).card := by
  obtain ⟨_,t⟩ := m
  obtain ⟨i,s,B,a,k,g,_⟩ := (mem_filter.mp t).2
  obtain ⟨x,u,y,v,d⟩ := g
  have inc (w) (l : w ∈ B) : cloud G S w ∈ offers G S D :=
    mem_filter.mpr ⟨mem_univ _,i,s,B,a,k,⟨x,u,y,v,d⟩,w,l,rfl⟩
  exact (card_pair d).ge.trans (card_le_card (insert_subset (inc x u)
    (singleton_subset_iff.mpr (inc y v))))

theorem smallHall (size : R.card ≤ 2)
    (rich : ∀ D ∈ R, (offers G S D).Nonempty) :
    ∀ J ⊆ R, J.card ≤ (J.biUnion (offers G S)).card := by
  intro J sub
  by_cases e : J.Nonempty
  · obtain ⟨D,m⟩ := e
    exact ((card_le_card sub).trans size).trans ((offersTwo (rich D (sub m))).trans
      (card_le_card (subset_biUnion_of_mem _ m)))
  simp [not_nonempty_iff_eq_empty.mp e]

/-- If every one of three components has a mixed triple, all
requests, even at vertices with only two high neighbors, lie on
the same two high cliques. -/
theorem Least.threeNarrow (h : Least G S)
    (size : (components G (lowPart G 4 S)).card = 3)
    (rich : ∀ D ∈ components G (lowPart G 4 S), (offers G S D).Nonempty) :
    ∃ P : Finset (Finset V), P.card = 2 ∧
      ∀ D ∈ components G (lowPart G 4 S), ∀ x y, Request G (highs G S) D x y →
        cloud G S x ∈ P ∧ cloud G S y ∈ P := by
  let C := components G (lowPart G 4 S)
  obtain ⟨J,sub,lt⟩ := h.shortage
  have eq : J = C := by
    apply eq_of_subset_of_card_le sub
    by_contra! short
    have bound : J.card ≤ 2 := by omega
    exact lt.not_ge (smallHall bound (fun _ n => rich _ (sub n)) J Subset.rfl)
  subst J
  obtain ⟨B,n⟩ := card_pos.mp (show 0 < C.card by unfold C; omega)
  have two := (offersTwo (rich _ n)).trans
    (card_le_card (subset_biUnion_of_mem (offers G S) n))
  refine ⟨C.biUnion (offers G S),two.antisymm' (by unfold C at *; omega),?_⟩
  intro D m x y a
  have bound : (C.erase D).card ≤ 2 := by rw [card_erase_of_mem m,size]
  have hall := smallHall bound (fun _ z => rich _ (mem_erase.mp z).2)
  have inc : (C.erase D).biUnion (offers G S) ⊆ C.biUnion (offers G S) :=
    biUnion_subset_biUnion_of_subset_left _ (erase_subset ..)
  exact ⟨inc (h.escape rfl hall a),inc (h.escape rfl hall a.flip)⟩

end BK9.V3.Agreement
