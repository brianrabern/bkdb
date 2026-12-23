import ProjectionOrder

/-! # IX §3. Groups at a putative order-nine projection -/

namespace BK9.V3.Static
open Finset SimpleGraph OneProjection
variable {V : Type*} [DecidableEq V] [Finite V] {G H : SimpleGraph V}
variable [DecidableRel G.Adj] {S X Q : Finset V} {P : Finset (Finset V)} {x y v : V}

theorem OneProjection.nine_charge (p : OneProjection G S P H X x y) (size : X.card = 9) :
    X ∩ highs G S = sevenHighs G S P ∧ (smallHighs G S P).card = 0 ∧
      weight G S P (lowPart G 4 S) = 0 ∧ internal G S P X = 2 := by
  have count : (X ∩ highs G S).card = 4 :=
    (p.cases_order.2.resolve_left (fun h => by omega)).2
  have sub : X ∩ highs G S ⊆ sevenHighs G S P ∪ smallHighs G S P := by
    intro u hu
    have := (p.paid_high hu).1
    have hi := (mem_inter.mp hu).2
    by_cases eq : (group P u).card = 3
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,eq⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,by omega⟩)
  have le := (card_le_card sub).trans (card_union_le ..)
  have := p.data.charge_split
  have := p.data.bounds
  have := p.balance
  have := p.high_bound
  unfold localHighs at *
  have zero : (smallHighs G S P).card = 0 := by omega
  rw [card_eq_zero.mp zero,union_empty] at sub
  exact ⟨eq_of_subset_of_card_le sub (by omega),zero,by omega,by omega⟩

structure Nine (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) (H : SimpleGraph V) (X : Finset V) (x y : V) : Prop
    extends OneProjection G S P H X x y where
  size : X.card = 9
  outside : ExternalPair G S P X x y

namespace Nine
variable (p : Nine G S P H X x y)
include p

theorem triple (hv : v ∈ X ∩ highs G S) : (group P v).card = 3 :=
  (mem_filter.mp ((p.nine_charge p.size).1 ▸ hv : v ∈ sevenHighs G S P)).2

theorem met_group (q : Q ∈ P) (hit : (Q ∩ X).Nonempty) :
    (Q ∩ (X ∩ highs G S)).Nonempty ∧ Q.card = 3 := by
  have meet : (Q ∩ (X ∩ highs G S)).Nonempty := by
    obtain ⟨u,h⟩ := hit
    obtain ⟨uq,ux⟩ := mem_inter.mp h
    rcases p.data.high_or_low (p.sub.1 ux) with hi | lo
    · exact ⟨u,mem_inter.mpr ⟨uq,mem_inter.mpr ⟨ux,hi⟩⟩⟩
    · obtain ⟨w,wq,wh⟩ := p.data.contains _ q
      exact ⟨w,mem_inter.mpr ⟨wq,mem_inter.mpr ⟨p.low_mates q uq
        (mem_inter.mpr ⟨ux,lo⟩) wq,wh⟩⟩⟩
  obtain ⟨v,hv⟩ := meet
  obtain ⟨vq,hi⟩ := mem_inter.mp hv
  exact ⟨⟨v,hv⟩,(congrArg card (p.data.group_eq q vq).symm).trans (p.triple hi)⟩

omit [Finite V] in
theorem loss (hv : v ∈ X ∩ highs G S) :
    degIn G (group P v \ X) v = (group P v \ X).card := by
  obtain ⟨vx,hi⟩ := mem_inter.mp hv
  have eq : anchors G (group P v \ X) v = group P v \ X := by
    apply filter_true_of_mem
    intro u hu
    exact p.data.star _ (p.data.group_mem hi) v (p.data.high_self hi) hi u
      (mem_sdiff.mp hu).1 (fun e => (mem_sdiff.mp hu).2 (e ▸ vx))
  exact congrArg card eq

omit p in
def partialHighs (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) (X : Finset V) :=
  (X ∩ highs G S).filter fun v => ¬ group P v ⊆ X

theorem partial_count : (partialHighs G S P X).card = 2 := by
  have total := (p.nine_charge p.size).2.2.2
  rw [← total,partialHighs,card_filter,internal]
  apply sum_congr rfl
  intro v hv
  rw [p.loss hv]
  obtain ⟨vx,hi⟩ := mem_inter.mp hv
  have le := p.at_most_one p.outside (p.data.group_mem hi)
    ⟨v,mem_inter.mpr ⟨vx,p.data.high_self hi⟩⟩
  split
  · rename_i no
    have := card_pos.mpr (sdiff_nonempty.mpr no)
    omega
  · rename_i yes
    rw [sdiff_eq_empty_iff_subset.mpr (not_not.mp yes),card_empty]

theorem partial_eq (hv : v ∈ partialHighs G S P X) :
    group P v ∩ X = partialHighs G S P X ∧ (group P v \ X).card = 1 := by
  obtain ⟨h,no⟩ := mem_filter.mp hv
  have size := p.triple h
  obtain ⟨vx,hi⟩ := mem_inter.mp h
  have q := p.data.group_mem hi
  have le := p.at_most_one p.outside q ⟨v,mem_inter.mpr ⟨vx,p.data.high_self hi⟩⟩
  have pos := card_pos.mpr (sdiff_nonempty.mpr no)
  have := card_sdiff_add_card_inter (group P v) X
  refine ⟨eq_of_subset_of_card_le ?_ (by rw [p.partial_count];omega),by omega⟩
  intro w hw
  obtain ⟨wq,wx⟩ := mem_inter.mp hw
  have wh := (p.data.high_or_low (p.sub.1 wx)).resolve_right
    (fun lo => no (p.low_mates q wq (mem_inter.mpr ⟨wx,lo⟩)))
  exact mem_filter.mpr ⟨mem_inter.mpr ⟨wx,wh⟩,by rw [p.data.group_eq q wq];exact no⟩

omit p in
def met (P : Finset (Finset V)) (X : Finset V) := P.filter fun Q => (Q ∩ X).Nonempty

theorem one_missing : ∃ w, w ∉ X ∧ (met P X).biUnion id \ X = {w} := by
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (partialHighs G S P X).card by rw [p.partial_count];decide)
  obtain ⟨same,one⟩ := p.partial_eq hv
  obtain ⟨w,eq⟩ := card_eq_one.mp one
  have wh : w ∈ group P v \ X := eq.symm ▸ mem_singleton_self _
  obtain ⟨vx,hi⟩ := mem_inter.mp (mem_filter.mp hv).1
  have vg := p.data.high_self hi
  have q := p.data.group_mem hi
  refine ⟨w,(mem_sdiff.mp wh).2,?_⟩
  rw [← eq]
  apply Subset.antisymm
  · intro a ha
    obtain ⟨h,out⟩ := mem_sdiff.mp ha
    obtain ⟨Q,hq,aq⟩ := mem_biUnion.mp h
    obtain ⟨qp,hit⟩ := mem_filter.mp hq
    obtain ⟨u,hu⟩ := (p.met_group qp hit).1
    obtain ⟨uq,uh⟩ := mem_inter.mp hu
    have gu := p.data.group_eq qp uq
    have lost : u ∈ partialHighs G S P X := mem_filter.mpr
      ⟨uh,fun k => out (k (gu.symm ▸ aq))⟩
    rw [← same] at lost
    have g := p.data.group_eq q (mem_inter.mp lost).1
    rw [← g,gu]
    exact mem_sdiff.mpr ⟨aq,out⟩
  · exact sdiff_subset_sdiff
      (fun u hu => mem_biUnion.mpr ⟨group P v,mem_filter.mpr
        ⟨q,⟨v,mem_inter.mpr ⟨vg,vx⟩⟩⟩,hu⟩) Subset.rfl

omit p [Finite V] in
theorem ungrouped_iff : v ∈ ungrouped X P ↔ v ∈ X ∧ ∀ Q ∈ P, v ∉ Q := by
  rw [ungrouped,mem_filter]
  refine and_congr_right (fun _ => ?_)
  constructor
  · intro empty Q q vq
    have self : v ∈ group P v := mem_group.mpr ⟨Q,q,vq,vq⟩
    exact notMem_empty v (empty ▸ self)
  · intro none
    apply eq_empty_of_forall_notMem
    intro w hw
    obtain ⟨Q,q,vq,_⟩ := mem_group.mp hw
    exact none Q q vq

omit [Finite V] in
theorem ungrouped_low : ungrouped X P ⊆ X ∩ lowPart G 4 S := by
  intro v hv
  obtain ⟨vx,none⟩ := ungrouped_iff.mp hv
  refine mem_inter.mpr ⟨vx,(p.data.high_or_low (p.sub.1 vx)).resolve_left ?_⟩
  intro hi
  exact none _ (p.data.group_mem hi) (p.data.high_self hi)

/-- The ungrouped part has order one or four regardless of the pattern
of the remaining seven groups. -/
theorem ungrouped_size : (ungrouped X P).card = 1 ∨ (ungrouped X P).card = 4 := by
  let B := (met P X).biUnion id
  have pair : Set.PairwiseDisjoint (↑(met P X) : Set (Finset V)) id :=
    fun Q q R r ne => p.data.disjoint _ (mem_filter.mp q).1 _ (mem_filter.mp r).1 ne
  have three (Q) (hq : Q ∈ met P X) : (id Q).card = 3 :=
    (p.met_group (mem_filter.mp hq).1 (mem_filter.mp hq).2).2
  have n : B.card = (met P X).card * 3 := by
    rw [show B = _ from rfl,card_biUnion pair,sum_const_nat three]
  have ue : X \ B = ungrouped X P := by
    ext v
    rw [mem_sdiff,ungrouped_iff]
    constructor
    · rintro ⟨vx,no⟩
      exact ⟨vx,fun Q q vq => no (mem_biUnion.mpr
        ⟨Q,mem_filter.mpr ⟨q,⟨v,mem_inter.mpr ⟨vq,vx⟩⟩⟩,vq⟩)⟩
    · rintro ⟨vx,none⟩
      refine ⟨vx,?_⟩
      intro h
      obtain ⟨Q,q,hit⟩ := mem_biUnion.mp h
      exact none Q (mem_filter.mp q).1 hit
  have d := card_sdiff_add_card_inter X B
  rw [ue,p.size,inter_comm] at d
  obtain ⟨w,_,eq⟩ := p.one_missing
  have k := card_sdiff_add_card_inter B X
  rw [show B \ X = {w} from eq,card_singleton] at k
  have number := p.data.local_count p.sub.1
  have := p.size
  have := p.cases_order
  have := card_le_card p.ungrouped_low
  unfold localLows at *
  omega

end Nine
end BK9.V3.Static
