import NinePalette

/-! # The eleven vertices forced by the count -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

variable {A B L U : Finset V} {F : SimpleGraph V} [DecidableRel F.Adj]

open Relation LowTriangle

variable {t h : Sides V}
open Avoid

structure Fan (G : SimpleGraph V) [DecidableRel G.Adj] (T D R : Finset V) : Prop where
  tri : G.IsNClique 3 T
  four : G.IsNClique 4 D
  reps : R.card = 4
  away : Disjoint T D
  off : Disjoint R D
  apart : ∀ x ∈ T, ∀ v ∈ D, ¬ G.Adj x v
  independent : ∀ x ∈ R, ∀ y ∈ R, ¬ G.Adj x y
  full : ∀ x ∈ R, Completes G T x
  pair : ∀ x ∈ R, degIn G D x = 2
  cover : ∀ v ∈ D, ∃ x ∈ R, G.Adj x v

theorem forced_fan (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (a : P.Appears G r K b h J W T x y) : ∃ B D R, Fan G B D R := by
  classical
  obtain ⟨⟨B,D⟩,L,size,all⟩ := four_reps m sel a
  obtain ⟨u,ul⟩ := card_pos.mp (show 0 < L.card by omega)
  obtain ⟨s,path,F,dec,U,v,i,eq⟩ := all u ul
  change D = rest U B u v at eq
  subst D
  let Q := rest U B u v
  have vk : P.OfKind G r K b h v (B,Q) := by
    simpa only [Q,LowTriangle.rest,insert_comm v u] using i.swap.kind path
  obtain ⟨R,inc,sub,sz⟩ := exists_subsuperset_card_eq
    (show ({u,v} : Finset V) ⊆ insert v L from insert_subset (mem_insert_of_mem ul) (singleton_subset_iff.mpr (mem_insert_self ..))) (card_le_two.trans (by decide : 2 ≤ 4))
    (size.trans (card_le_card (subset_insert ..)))
  have kind (z) (hz : z ∈ R) : P.OfKind G r K b h z (B,Q) := by
    rcases mem_insert.mp (sub hz) with rfl | zl
    · exact vk
    exact all _ zl
  refine ⟨B,Q,R,i.tri,i.body,sz,?_,?_,?_,fun _ hx _ hy =>
    (kind _ hx).rep.independent m sel (kind _ hy).rep,?_,?_,?_⟩
  · exact Finset.disjoint_left.mpr fun z zb zq =>
      (mem_sdiff.mp zq).2 (mem_insert_of_mem (mem_insert_of_mem zb))
  · exact Finset.disjoint_left.mpr fun z zr zq =>
      i.still m sel _ zq ((kind z zr).rep.potential m sel)
  · intro z zb w wq e
    exact i.d.no_cross zb wq (induced_of_slack m i.few.1 i.q.1 (by simp [i.q.2.2.2])
      (mem_filter.mp (i.d.low zb)).1 (mem_sdiff.mp wq).1 e)
  · intro z zr
    obtain ⟨_,_,_,_,_,_,j,_⟩ := kind _ zr
    exact j.sees
  · intro z zr
    obtain ⟨_,_,_,_,Y,w,j,eq⟩ := kind _ zr
    change Q = rest Y B z w at eq
    rw [eq]
    exact j.pair m
  intro z zq
  rcases (i.d.low_four i.q.1.critical i.q.2.1).2.2 _ zq with k | k
  · exact ⟨u,inc (mem_insert_self ..),i.q.1.edges k.1⟩
  exact ⟨v,inc (by simp),i.q.1.edges k.1⟩

namespace Fan
open MuleLists
variable (p : Fan G T D R)

omit [Fintype V] [DecidableEq V] in
include p in
theorem side : Disjoint R T :=
  Finset.disjoint_left.mpr fun _ hr => (p.full _ hr).outside

omit [Fintype V] in
theorem clique_count {n : ℕ} (cl : G.IsNClique n T) (i : v ∈ T) :
    n ≤ degIn G T v + 1 := by
  have le := le_degIn_of_subset (G := G) (v := v) (erase_subset v T)
    (fun _ k => cl.isClique i (mem_erase.mp k).2 (mem_erase.mp k).1.symm)
  rw [card_erase_of_mem i,cl.card_eq] at le
  omega

theorem list_size (m : Reverse.Minimum G) (S : Finset V) (c : V → ℕ) (v : V) :
    degIn G S v ≤ (range 8 \ seen G c (univ \ S) v).card + 1 := by
  have le := (degIn_le_degree (G := G) (S ∪ (univ \ S)) v).trans (m.degree_le _)
  rw [degIn_union (disjoint_sdiff_self_right)] at le
  have := card_seen_le (G := G) c (univ \ S) v
  have b := le_card_sdiff (seen G c (univ \ S) v) (range 8)
  rw [card_range] at b
  omega

include p
omit [Fintype V] in
theorem lists {L : V → Finset ℕ}
    (lb : ∀ v, degIn G (T ∪ D ∪ R) v ≤ (L v).card + 1) :
    Palette D R (anchors G D) L ∧ ∀ v ∈ T, 5 ≤ (L v).card := by
  have d := Finset.disjoint_union_left.mpr ⟨p.side.symm,p.off.symm⟩
  have le v := lb v
  simp only [degIn_union d,degIn_union p.away] at le
  refine ⟨⟨p.four.card_eq,p.reps,fun _ h => ⟨filter_subset ..,p.pair _ h⟩,?_,?_,?_⟩,?_⟩
  · intro v hv
    obtain ⟨x,hx,e⟩ := p.cover v hv
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,mem_anchors.mpr ⟨hv,e⟩⟩⟩
  · intro v hv
    have hi : (fans R (anchors G D) v).card ≤ degIn G R v :=
      le_degIn_of_subset (filter_subset ..) (fun _ h => (mem_anchors.mp (mem_filter.mp h).2).2.symm)
    have := le v
    have := clique_count p.four hv
    omega
  · intro x hx
    have := le x
    have := p.pair _ hx
    have := p.tri.card_eq.ge.trans (le_degIn_of_subset (Subset.refl T) (p.full x hx))
    omega
  intro v hv
  have := le v
  have := clique_count p.tri hv
  have := p.reps.ge.trans (le_degIn_of_subset (G := G) (v := v) (Subset.refl R)
    (fun x hx => (p.full x hx v hv).symm))
  omega

end Fan

#print axioms forced_fan
end ThreeEdges.Support.Policy
