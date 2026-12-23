import ThreeTipsFamily

/-! A353 v2 VIII §5. Supplying the original-witness inputs for XII §2. -/

namespace BK9.V3.Partition.WitnessGroups
open Finset Inactive Static

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D U Q R : Finset V}
  {T : V → Finset V} {x y z u v a b i : V} {p q : Position V}
  (s : WitnessGroups G J p q D W U T)

include s

theorem label_same (lab : q.right i = some (R,z)) (hx : x ∈ U)
    (meet : ¬ Disjoint R (four T x)) : R = four T x := by
  obtain ⟨_,j,w,other⟩ := s.labelled _ hx
  have eq : i = j := by_contra fun ne => meet (s.stable.right.apart _ _ _ _ _ _ lab other ne)
  subst j
  rw [lab] at other
  exact (Prod.mk.inj (Option.some.inj other)).1

theorem inactive_label (hx : x ∈ U) :
    (T x).card = 3 ∧ T x ⊆ lowPart J 4 W ∧ CliqueOn J (four T x) := by
  obtain ⟨out,i,z,lab⟩ := s.labelled _ hx
  obtain ⟨hw,hi⟩ := mem_filter.mp (s.inactive hx)
  have card := (s.stable.right.label _ _ _ lab).four.card_eq
  obtain ⟨_,low,edges⟩ := s.full.protected_mates s.min s.tied hw hi.ge lab (mem_insert_self ..)
  rw [four,card_insert_of_notMem out] at card
  rw [four,erase_insert out] at low
  exact ⟨by omega,low,edges⟩

theorem inactive_apart (hx : x ∈ U) (hy : y ∈ U) (diff : x ≠ y) :
    Disjoint (four T x) (four T y) := by
  by_contra meet
  obtain ⟨_,i,z,lab⟩ := s.labelled _ hx
  have eq := s.label_same lab hy meet
  have hit : x ∈ four T y := eq ▸ (mem_insert_self x (T x))
  have low := (s.inactive_label hy).2.1 ((mem_insert.mp hit).resolve_left diff)
  exact disjoint_left.mp StaticCore.high_low (s.inactive hx) low

theorem missing_zero (bounds : GroupBounds G J p q D W U)
    (hx : x ∈ active J W U) (big : Large G x) (ha : a ∈ highGroup G q.B x)
    (hb : b ∈ highGroup G q.B x) (diff : a ≠ b) (miss : ¬ J.Adj a b) :
    a ∉ labels U T ∧ incoming J W (activeGroups G J q.B W U) U a = 0 := by
  obtain ⟨hw,hi⟩ := mem_filter.mp (mem_sdiff.mp hx).1
  have high := s.high (mem_sdiff.mp hx).1
  obtain ⟨X,c,_,eq,_,_⟩ := high.group_large s.min s.tied big
  have la := c.large (mem_inter.mp (eq ▸ ha : a ∈ X ∩ q.H)).1
  obtain ⟨_,_,_,ax,init⟩ := s.witness.large_omission s.min s.tied s.declared hw hi.ge
    big ha hb diff miss
  have four : (anchors G q.B a).card = 4 := by
    rw [ax,(high.four s.min s.stable.primary.flip).card_eq]
  rw [← ax] at init
  refine ⟨s.no_label la,ThreeTips.zero_deg ?_⟩
  intro y hy edge
  have ay := bounds.large a ((s.star hx).1 ha) la four init y hy edge.1
  apply edge.2
  rw [same_group,s.group_eq hy,highGroup,← ay,ax]
  exact ha

theorem data (bounds : GroupBounds G J p q D W U) :
    Data J W (activeGroups G J q.B W U) U T := by
  refine ⟨s.full.critical,s.cap,s.inactive,fun _ hx => (s.inactive_label hx).1,
    fun _ hx => (s.inactive_label hx).2.1,fun _ hx => (s.inactive_label hx).2.2,
    fun _ hx _ hy => s.inactive_apart hx hy,?_,?_,fun _ h _ k => s.apart h k,?_,?_,?_,?_,?_,
    bounds.low_cap,bounds.tip_cap,?_,?_,?_⟩
  · intro Q hQ
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hQ
    exact (s.star hx).1
  · intro Q hQ
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hQ
    exact (s.star hx).2.1
  · intro Q hQ
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hQ
    exact ⟨x,mem_highGroup ..,hx⟩
  · exact fun x hx => ⟨_,mem_image_of_mem _ hx,mem_highGroup ..⟩
  · intro Q hQ x xq hx
    rw [s.own hQ xq hx]
    exact (s.star hx).2.2
  · intro x hx y hy e
    rw [s.group_eq hx,highGroup,bounds.separate x hx y hy e]
    exact mem_highGroup ..
  · intro Q hQ
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hQ
    exact s.excludes hx
  · intro Q hQ size v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hQ
    obtain ⟨vw,out⟩ := mem_sdiff.mp hv
    have hi := s.high (mem_sdiff.mp hx).1
    apply le_trans _ ((hi.four_group s.min s.tied size).2.2 v (s.full.sub vw) out)
    exact card_le_card fun _ h =>
      mem_anchors.mpr ⟨(mem_anchors.mp h).1,s.full.edges (mem_anchors.mp h).2⟩
  · exact fun _ hQ size => disjoint_left.mpr fun _ hu => s.no_label (s.eight_large hQ size _ hu)
  intro Q hQ size u hu v hv diff miss
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hQ
  have big := ((s.high (mem_sdiff.mp hx).1).four_group s.min s.tied size).1
  exact (s.missing_zero bounds hx big hu hv diff miss).2

end BK9.V3.Partition.WitnessGroups
