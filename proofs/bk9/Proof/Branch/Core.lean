import Branch.Plan

/-! Capacity in the remaining groups. Two links per selected position leave none available for a second selected endpoint. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {T P : Finset V} {x y h : V}

variable {X Y Z R A B : Finset V} {a b c u v w t z : V}

namespace Base
variable {D : Base E} {e g : Finset V}

theorem Plan.tight (p : D.Plan) (q : D.Good X) (l : D.Link x y) (a : x ∉ X)
    (b : y ∉ X) (i : p.r x = p.N) (_j : p.r y = p.N) : False := by
  classical
  let G := D.groups.filter fun g => ∃ u ∈ g, p.r u = p.N
  let S := G.biUnion id
  have group (g) (m : g ∈ G) := group_iff.mp (mem_filter.mp m).1
  have dis : (G : Set (Finset V)).PairwiseDisjoint id := by
    intro g m e n ne
    exact disjoint_left.mpr fun _ h k => ne ((group _ m).eq (group _ n) h k)
  have count : 3 * G.card ≤ S.card := by
    unfold S
    rw [card_biUnion dis]
    have s := sum_le_sum (s := G) (f := fun _ => 3) (g := fun g => g.card)
      (fun g m => (group g m).sz)
    simpa [mul_comm] using s
  have few : (S \ X).card ≤ G.card := by
    have sub : S \ X ⊆ G.biUnion (fun g => g \ X) := by
      intro u h
      obtain ⟨m,n⟩ := mem_sdiff.mp h
      obtain ⟨g,k,t⟩ := mem_biUnion.mp m
      exact mem_biUnion.mpr ⟨g,k,mem_sdiff.mpr ⟨t,n⟩⟩
    refine ((card_le_card sub).trans card_biUnion_le).trans ?_
    have z : ∀ g ∈ G, (g \ X).card ≤ 1 := by
      intro g m
      exact card_le_one.mpr fun _ u _ v => q.solo (group _ m).mem (mem_sdiff.mp u).1
        (mem_sdiff.mp v).1 (mem_sdiff.mp u).2 (mem_sdiff.mp v).2
    simpa using (sum_le_sum z)
  have here (u) (m : D.Pos u) (h : p.r u = p.N) : u ∈ S := by
    obtain ⟨g,k,l⟩ := m
    exact mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨group_iff.mpr k,u,l,h⟩,l⟩
  let L (u) := (S ∩ X).filter (D.Link u)
  have covers : S ∩ X ⊆ (S \ X).biUnion L := by
    intro u m
    obtain ⟨v,w⟩ := mem_inter.mp m
    obtain ⟨g,k,n⟩ := mem_biUnion.mp v
    obtain ⟨h,z,t,top⟩ := mem_filter.mp k
    obtain ⟨c,uc,_,mc⟩ := p.order.core _ h u n ((p.order.same _ h _ n _ t).trans top)
    exact mem_biUnion.mpr ⟨c,mem_sdiff.mpr ⟨here c uc.2.1 mc,uc.2.2.1 X q w⟩,
      mem_filter.mpr ⟨m,uc.rev⟩⟩
  have le (u) (_ : u ∈ S \ X) : (L u).card ≤ 2 := by
    by_contra! d
    obtain ⟨v,w,t,m,n,o,vw,vt,wt⟩ := two_lt_card_iff.mp d
    exact wt ((mem_filter.mp m).2.two (mem_filter.mp n).2 (mem_filter.mp o).2 vw vt)
  have strict : (L x).card < 2 := by
    by_contra! d
    obtain ⟨v,m,w,n,ne⟩ := one_lt_card.mp d
    have out (z) (h : z ∈ L x) : y ≠ z :=
      fun e => b (e ▸ (mem_inter.mp (mem_filter.mp h).1).2)
    exact ne (l.two (mem_filter.mp m).2 (mem_filter.mp n).2 (out _ m) (out _ n))
  have d := sum_lt_sum le ⟨x,mem_sdiff.mpr ⟨here x l.1 i,a⟩,strict⟩
  have c := lt_of_le_of_lt ((card_le_card covers).trans card_biUnion_le) d
  simp only [sum_const,smul_eq_mul] at c
  have := card_sdiff_add_card_inter S X
  omega

end Base
end BK9.Branch
