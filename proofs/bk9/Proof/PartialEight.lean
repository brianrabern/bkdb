import OneProjection

/-! # IX §3. A partial eight costs three internal cut edges -/

namespace BK9.V3.Static.OneProjection
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Finite V] {G H : SimpleGraph V}
variable [DecidableRel G.Adj] {S X Q : Finset V}
variable {P : Finset (Finset V)} {x y v : V}
variable (p : OneProjection G S P H X x y)
include p

theorem balance :
    4 ≤ cut G S X ∧
    3 * cut G S X + internal G S P X + weight G S P X = 18 ∧
    (localLows G S X : ℤ) - localHighs G S X = 9 - 2 * cut G S X := by
  classical
  have m := p.data.toStaticCore
  have b := p.toProjection.one_bounds m p.one
  have := p.toProjection.identity m
  have := p.toProjection.potential_eq m
  have := p.ore.potential_five
  have := p.one
  omega

omit [Finite V] in
theorem lost (q : Q ∈ eights P) (vQ : v ∈ Q) (vx : v ∈ X) :
    (Q \ X).card + (if v ∈ ({x,y} : Finset V) then 1 else 0) ≤ degIn G (S \ X) v := by
  have sub : Q \ X ⊆ anchors G (S \ X) v := by
    intro w hw
    obtain ⟨wq,wo⟩ := mem_sdiff.mp hw
    exact mem_anchors.mpr ⟨mem_sdiff.mpr ⟨p.data.support _ (mem_filter.mp q).1 wq,wo⟩,
      p.data.clique _ (mem_filter.mp q).1 v vQ w wq (fun e => wo (e ▸ vx))⟩
  split
  · rename_i h
    obtain ⟨u,hu,e,out⟩ := p.paid _ h
    exact card_lt_card ((ssubset_iff_of_subset sub).mpr
      ⟨u,mem_anchors.mpr ⟨hu,e⟩,fun k => out Q q (mem_sdiff.mp k).1⟩)
  · exact card_le_card sub

theorem partial_group (q : Q ∈ eights P) (hit : (X ∩ Q).Nonempty) :
    (X ∩ Q).card = 3 ∧ X ∩ Q ⊆ X ∩ highs G S ∧ 3 ≤ internal G S P X := by
  classical
  obtain ⟨w,wq,wo⟩ := not_subset.mp (p.no_whole q)
  have sub : X ∩ Q ⊆ X ∩ highs G S := by
    intro u hu
    obtain ⟨ux,uq⟩ := mem_inter.mp hu
    have hi := (p.data.high_or_low (p.sub.1 ux)).resolve_right (fun low =>
      wo (p.toProjection.closed u (mem_inter.mpr ⟨ux,low⟩) w
        (p.data.support Q (mem_filter.mp q).1 wq)
        (p.data.clique Q (mem_filter.mp q).1 u uq w wq (fun e => wo (e ▸ ux)))))
    exact mem_inter.mpr ⟨ux,hi⟩
  obtain ⟨v,hv⟩ := hit
  obtain ⟨vx,vq⟩ := mem_inter.mp hv
  have lost := p.lost q vq vx
  have d := p.degree vx
  have := p.data.cap _ (p.sub.1 vx)
  have := p.critical.min_degree vx
  have := card_pos.mpr (show (Q \ X).Nonempty from ⟨w,mem_sdiff.mpr ⟨wq,wo⟩⟩)
  have sum := card_sdiff_add_card_inter Q X
  rw [inter_comm Q X,(mem_filter.mp q).2] at sum
  have size : (X ∩ Q).card = 3 := by omega
  refine ⟨size,sub,?_⟩
  have one (u) (hu : u ∈ X ∩ Q) : 1 ≤ degIn G (group P u \ X) u := by
    obtain ⟨ux,uq⟩ := mem_inter.mp hu
    rw [p.data.group_eq (mem_filter.mp q).1 uq]
    exact degIn_pos_iff.mpr ⟨w,mem_sdiff.mpr ⟨wq,wo⟩,
      p.data.clique _ (mem_filter.mp q).1 u uq w wq (fun e => wo (e ▸ ux))⟩
  have le := (sum_le_sum one).trans (sum_le_sum_of_subset sub)
  rw [sum_const,smul_eq_mul,mul_one,size] at le
  exact le

/-- Every vertex of Z is in an eight group, hence contributes at least one
cut edge beyond the contributions of the two endpoints. -/
theorem lower_cut {Z : Finset V} (sub : Z ⊆ X)
    (groups : ∀ u ∈ Z, ∃ Q ∈ eights P, u ∈ Q) : Z.card + 2 ≤ cut G S X := by
  classical
  have step (u) (hu : u ∈ X) : (if u ∈ Z then 1 else 0) +
      (if u ∈ ({x,y} : Finset V) then 1 else 0) ≤ degIn G (S \ X) u := by
    by_cases uz : u ∈ Z
    · obtain ⟨Q,q,uq⟩ := groups u uz
      have := card_pos.mpr (sdiff_nonempty.mpr (p.no_whole q))
      have := p.lost q uq hu
      rw [ite_eq_left uz]
      omega
    rw [ite_eq_right uz,zero_add]
    split
    · rename_i h
      obtain ⟨w,hw,e,_⟩ := p.paid _ h
      exact degIn_pos_iff.mpr ⟨w,hw,e⟩
    · omega
  have le := sum_le_sum step
  have eq (A : Finset V) (as : A ⊆ X) : (X.filter fun u => u ∈ A) = A := by
    ext u
    exact mem_filter.trans ⟨fun k => k.2,fun k => ⟨as k,k⟩⟩
  rw [sum_add_distrib,← card_filter,← card_filter,eq Z sub,
    eq _ (p.pair_sub.trans inter_subset_left),card_pair p.edge.ne] at le
  exact le

theorem no_eight (q : Q ∈ eights P) : Disjoint X Q := by
  by_contra no
  obtain ⟨size,sub,cost⟩ := p.partial_group q (not_disjoint_iff_nonempty_inter.mp no)
  have lower := p.lower_cut (Z := X ∩ Q) inter_subset_left
    (fun _ h => ⟨Q,q,(mem_inter.mp h).2⟩)
  have := p.balance
  have zero : weight G S P X = 0 := by omega
  have all (u) (hu : u ∈ X ∩ highs G S) : ∃ R ∈ eights P, u ∈ R := by
    obtain ⟨ux,hi⟩ := mem_inter.mp hu
    have z := zero_charge zero ux
    rw [charge,ite_eq_left hi] at z
    have k := p.data.group_mem hi
    have := p.data.size _ k
    exact ⟨_,mem_filter.mpr ⟨k,by omega⟩,p.data.high_self hi⟩
  have := p.lower_cut inter_subset_left all
  have same : X ∩ Q = X ∩ highs G S := eq_of_subset_of_card_le sub (by omega)
  have pair := p.pair_sub
  rw [← same] at pair
  have xq := (mem_inter.mp (pair (mem_insert_self ..))).2
  have yq : y ∈ Q := (mem_inter.mp (pair (by simp))).2
  exact p.edge.missing (p.data.clique Q (mem_filter.mp q).1 x xq y yq p.edge.ne)

end BK9.V3.Static.OneProjection
