import PartialEight
import TriangleCut

/-! # IX §3. Only projections of order five or nine can remain -/

namespace BK9.V3.Static.OneProjection
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Finite V] {G H : SimpleGraph V}
variable [DecidableRel G.Adj] {S X Q : Finset V}
variable {P : Finset (Finset V)} {x y v : V}
variable (p : OneProjection G S P H X x y)
include p

theorem paid_high (hv : v ∈ X ∩ highs G S) :
    (group P v).card ≤ 3 ∧ 1 ≤ charge G S P v := by
  obtain ⟨vx,hi⟩ := mem_inter.mp hv
  have q := p.data.group_mem hi
  have small : (group P v).card ≤ 3 := by
    have := p.data.size _ q
    by_contra! ge
    have e : group P v ∈ eights P := mem_filter.mpr ⟨q,by omega⟩
    exact disjoint_left.mp (p.no_eight e) vx (p.data.high_self hi)
  rw [charge,ite_eq_left hi]
  omega

theorem high_bound : localHighs G S X ≤ weight G S P X ∧ weight G S P X ≤ 4 := by
  have le := sum_le_sum (fun v h => (p.paid_high (v := v) h).2)
  rw [sum_const,smul_eq_mul,mul_one] at le
  exact ⟨le.trans (sum_le_sum_of_subset inter_subset_left),
    (sum_le_sum_of_subset p.sub.1).trans p.data.bounds.2.2⟩

omit [Finite V] in
theorem five_highs (size : X.card = 5) : X ∩ highs G S = {x,y} := by
  refine Subset.antisymm ?_ p.pair_sub
  intro v hv
  obtain ⟨vx,hi⟩ := mem_inter.mp hv
  by_contra no
  have nx : v ≠ x := fun e => no (e.symm ▸ mem_insert_self ..)
  have ny : v ≠ y := fun e => no (e.symm ▸ mem_insert_of_mem (mem_singleton_self _))
  have old (u) (hu : u ∈ X) (ne : v ≠ u) : G.Adj v u := by
    have k := p.critical.five_clique size v vx u hu ne
    exact ((p.edge.adj _ vx _ hu).mp k).resolve_right
      (fun e => (Sym2.eq_iff.mp e).elim (fun h => nx h.1) (fun h => ny h.1))
  have a := p.data.separate v hi x p.xhigh (old x p.edge.hu nx)
  have b := p.data.separate v hi y p.yhigh (old y p.edge.hv ny)
  exact p.edge.missing (p.data.clique _ (p.data.group_mem hi) _ a _ b p.edge.ne)

theorem cases_order : cut G S X = 4 ∧
    ((X.card = 5 ∧ localHighs G S X = 2) ∨ (X.card = 9 ∧ localHighs G S X = 4)) := by
  have := p.high_bound
  have := p.balance
  have := p.data.local_count p.sub.1
  have n := p.ore.order
  have low : 2 ≤ localHighs G S X := by
    rw [← card_pair p.edge.ne]
    exact card_le_card p.pair_sub
  by_cases five : X.card = 5
  · have h : localHighs G S X = 2 := by rw [localHighs,p.five_highs five,card_pair p.edge.ne]
    omega
  · omega

omit [Finite V] in
theorem five_triangle (size : X.card = 5) : LowTriangle G S (X \ {x,y}) x y := by
  have sub := p.pair_sub.trans inter_subset_left
  have edge (u) (hu : u ∈ X \ {x,y}) (v) (hv : v ∈ X) (ne : u ≠ v) : G.Adj u v := by
    obtain ⟨ux,no⟩ := mem_sdiff.mp hu
    have k := p.critical.five_clique size u ux v hv ne
    refine ((p.edge.adj _ ux _ hv).mp k).resolve_right ?_
    intro e
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact no (by simp)
  refine ⟨by rw [card_sdiff_of_subset sub,size,card_pair p.edge.ne],?_,
    fun _ hu _ hv => edge _ hu _ (mem_sdiff.mp hv).1,
    p.sub.1 p.edge.hu,p.sub.1 p.edge.hv,p.edge.ne,p.edge.missing,?_,?_⟩
  · intro u hu
    obtain ⟨ux,no⟩ := mem_sdiff.mp hu
    apply (p.data.high_or_low (p.sub.1 ux)).resolve_left
    intro hi
    rw [← p.five_highs size] at no
    exact no (mem_inter.mpr ⟨ux,hi⟩)
  · intro u hu
    exact (edge u hu x p.edge.hu (by rintro rfl;exact (mem_sdiff.mp hu).2 (by simp))).symm
  · intro u hu
    exact (edge u hu y p.edge.hv (by rintro rfl;exact (mem_sdiff.mp hu).2 (by simp))).symm

omit p [Finite V] in
def ExternalPair (G : SimpleGraph V) (S : Finset V) (P : Finset (Finset V))
    (X : Finset V) (x y : V) : Prop :=
  ∀ v ∈ ({x,y} : Finset V), ∃ w ∈ S \ X, G.Adj v w ∧ group P w = ∅

omit [Finite V] in
theorem at_most_one (outside : ExternalPair G S P X x y) (q : Q ∈ P) (hit : (X ∩ Q).Nonempty) :
    (Q \ X).card ≤ 1 := by
  classical
  obtain ⟨u,h⟩ := hit
  obtain ⟨ux,uq⟩ := mem_inter.mp h
  have sub : Q \ X ⊆ anchors G (S \ X) u := by
    intro w hw
    obtain ⟨wq,wo⟩ := mem_sdiff.mp hw
    exact mem_anchors.mpr ⟨mem_sdiff.mpr ⟨p.data.support _ q wq,wo⟩,
      p.data.clique _ q u uq w wq (fun e => wo (e ▸ ux))⟩
  have d := p.degree ux
  have := p.data.cap _ (p.sub.1 ux)
  have := p.critical.min_degree ux
  split at d
  · rename_i paid
    obtain ⟨w,hw,e,empty⟩ := outside u paid
    have no : w ∉ Q \ X := by
      intro k
      have wq := (mem_sdiff.mp k).1
      rw [p.data.group_eq q wq] at empty
      exact notMem_empty _ (empty ▸ wq)
    have : (Q \ X).card < degIn G (S \ X) u :=
      card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨w,mem_anchors.mpr ⟨hw,e⟩,no⟩)
    omega
  · have : (Q \ X).card ≤ degIn G (S \ X) u := card_le_card sub
    omega

omit [Finite V] in
theorem low_mates (q : Q ∈ P) (vq : v ∈ Q) (lo : v ∈ X ∩ lowPart G 4 S) : Q ⊆ X := by
  intro u uq
  by_cases uv : v = u
  · exact uv ▸ (mem_inter.mp lo).1
  · exact p.toProjection.closed v lo u (p.data.support _ q uq) (p.data.clique _ q v vq u uq uv)

theorem no_five (outside : ExternalPair G S P X x y)
    (zero : (smallHighs G S P).card = 0) (size : X.card = 5) : False := by
  have whole (v) (hv : v ∈ X ∩ highs G S) :
      (group P v).card = 3 ∧ group P v ⊆ X := by
    obtain ⟨vx,hi⟩ := mem_inter.mp hv
    have k := p.data.group_mem hi
    have vg := p.data.high_self hi
    have three : (group P v).card = 3 := by
      have := (p.paid_high hv).1
      by_contra no
      have h := card_pos.mpr (show (smallHighs G S P).Nonempty from
        ⟨v,mem_filter.mpr ⟨hi,by omega⟩⟩)
      omega
    have pair := p.at_most_one outside k ⟨v,mem_inter.mpr ⟨vx,vg⟩⟩
    have count := card_sdiff_add_card_inter (group P v) X
    have many : 1 < (group P v ∩ X).card := by omega
    have vm := mem_inter.mpr ⟨vg,vx⟩
    obtain ⟨u,hu,ne⟩ := exists_mem_ne many v
    obtain ⟨ug,ux⟩ := mem_inter.mp hu
    have lo := (p.data.high_or_low (p.sub.1 ux)).resolve_left (fun high => by
      have a := mem_inter.mpr ⟨ux,high⟩
      have z := p.data.clique _ k v vg u ug ne.symm
      rw [p.five_highs size] at a hv
      simp only [mem_insert,mem_singleton] at a hv
      have := p.edge.missing
      have := z.symm
      grind)
    exact ⟨three,p.low_mates k ug (mem_inter.mpr ⟨ux,lo⟩)⟩
  obtain ⟨a,ax⟩ := whole x (p.pair_sub (by simp))
  obtain ⟨b,bx⟩ := whole y (p.pair_sub (by simp))
  have dis := p.data.disjoint _ (p.data.group_mem p.xhigh) _ (p.data.group_mem p.yhigh) p.separate
  have le := card_le_card (union_subset ax bx)
  rw [card_union_of_disjoint dis,a,b,size] at le
  omega

end BK9.V3.Static.OneProjection
