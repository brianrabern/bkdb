import ProjectionCycles
import OreContacts

/-! # IX §3. Degrees and whole eight groups in a one-edge projection -/

namespace BK9.V3.Static
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G H : SimpleGraph V}
variable [DecidableRel G.Adj] [DecidableRel H.Adj] {S X Q : Finset V}
variable {P : Finset (Finset V)} {x y v : V}

structure OneProjection (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) (H : SimpleGraph V) (X : Finset V) (x y : V) : Prop
    extends Projection G S H X where
  data : Static G S P
  edge : OneMissing G H X x y
  xhigh : x ∈ highs G S
  yhigh : y ∈ highs G S
  paid : ∀ v ∈ ({x,y} : Finset V), ∃ w ∈ S \ X, G.Adj v w ∧ ∀ Q ∈ eights P, w ∉ Q

namespace OneProjection
variable (p : OneProjection G S P H X x y)
include p

theorem one : removed H G X = 1 := by
  have star : NewStar G H X x {y} := by
    refine ⟨p.edge.hu,singleton_subset_iff.mpr p.edge.hv,by simp [p.edge.ne],?_⟩
    intro i hi j hj
    rw [p.edge.adj i hi j hj,Sym2.eq_iff,mem_singleton,mem_singleton]
    have := p.edge.missing
    have no : ¬ G.Adj y x := fun h => p.edge.missing h.symm
    grind
  exact star.number.trans (card_singleton _)

omit [DecidableRel H.Adj] in
theorem ore [Finite V] : FiveOreOn H X := by
  classical
  exact p.toProjection.one_ore p.data p.xhigh p.yhigh p.edge p.one

omit [DecidableRel H.Adj] in
theorem pair_sub : ({x,y} : Finset V) ⊆ X ∩ highs G S :=
  insert_subset (mem_inter.mpr ⟨p.edge.hu,p.xhigh⟩)
    (singleton_subset_iff.mpr (mem_inter.mpr ⟨p.edge.hv,p.yhigh⟩))

omit [DecidableRel H.Adj] in
theorem separate : group P x ≠ group P y := by
  intro eq
  have yg := p.data.high_self p.yhigh
  rw [← eq] at yg
  exact p.edge.missing (p.data.star _ (p.data.group_mem p.xhigh) _ (p.data.high_self p.xhigh)
    p.xhigh y yg p.edge.ne)

theorem degree (hv : v ∈ X) :
    degIn H X v + degIn G (S \ X) v =
      degIn G S v + (if v ∈ ({x,y} : Finset V) then 1 else 0) := by
  have add := degIn_union (G := G) (disjoint_sdiff (s := X) (t := S)) v
  rw [union_sdiff_of_subset p.sub.1] at add
  by_cases vx : v = x
  · subst v
    have same : anchors H X x = insert y (anchors G X x) := by
      ext u
      rw [mem_anchors,mem_insert,mem_anchors]
      by_cases hu : u ∈ X
      · rw [p.edge.adj _ hv _ hu,Sym2.eq_iff]
        simp [hu,p.edge.ne,or_comm]
      · have ne : u ≠ y := fun e => hu (e.symm ▸ p.edge.hv)
        tauto
    have d : degIn H X x = degIn G X x + 1 := by
      rw [degIn,same,card_insert_of_notMem (fun h => p.edge.missing (mem_anchors.mp h).2)]
      rfl
    simp only [mem_insert_self,↓reduceIte]
    omega
  by_cases vy : v = y
  · subst v
    have same : anchors H X y = insert x (anchors G X y) := by
      ext u
      rw [mem_anchors,mem_insert,mem_anchors]
      by_cases hu : u ∈ X
      · rw [p.edge.adj _ hv _ hu,Sym2.eq_iff]
        simp [hu,vx,or_comm]
      · have ne : u ≠ x := fun e => hu (e.symm ▸ p.edge.hu)
        tauto
    have d : degIn H X y = degIn G X y + 1 := by
      rw [degIn,same,card_insert_of_notMem (fun h => p.edge.missing (mem_anchors.mp h).2.symm)]
      rfl
    simp only [mem_insert,mem_singleton,or_true,↓reduceIte]
    omega
  have same : anchors H X v = anchors G X v := by
    apply filter_congr
    intro u hu
    rw [p.edge.adj _ hv _ hu,Sym2.eq_iff]
    simp [vx,vy]
  simp only [mem_insert,mem_singleton,vx,vy,or_self,↓reduceIte]
  rw [degIn,same]
  exact add.symm

theorem cap (v) (hv : v ∈ X) : degIn H X v ≤ 5 := by
  have := p.data.cap _ (p.sub.1 hv)
  have := p.degree hv
  split_ifs at * with k
  · obtain ⟨w,hw,e,_⟩ := p.paid _ k
    have : 0 < degIn G (S \ X) v := degIn_pos_iff.mpr ⟨w,hw,e⟩
    omega
  · omega

theorem budget_zero : budget H X = 0 := by
  apply sum_eq_zero
  exact fun v hv => Nat.sub_eq_zero_of_le (p.cap _ hv)

theorem contact_bound (q : Q ∈ eights P) (qx : Q ⊆ X) (hv : v ∈ X) (out : v ∉ Q) :
    degIn H Q v ≤ 2 ∧ (2 ≤ degIn H Q v → (v = x ∧ y ∈ Q) ∨ (v = y ∧ x ∈ Q)) := by
  have old := p.data.single _ (mem_filter.mp q).1 (mem_filter.mp q).2 v
    (mem_sdiff.mpr ⟨p.sub.1 hv,out⟩)
  have extra (u) (hu : u ∈ anchors H Q v) (no : u ∉ anchors G Q v) :
      (v = x ∧ u = y) ∨ (v = y ∧ u = x) := by
    obtain ⟨uq,e⟩ := mem_anchors.mp hu
    exact Sym2.eq_iff.mp (((p.edge.adj _ hv _ (qx uq)).mp e).resolve_left
      (fun k => no (mem_anchors.mpr ⟨uq,k⟩)))
  by_cases sub : anchors H Q v ⊆ anchors G Q v
  · have le : degIn H Q v ≤ 1 := (card_le_card sub).trans old
    exact ⟨by omega,fun _ => by omega⟩
  obtain ⟨a,ha,no⟩ := not_subset.mp sub
  have alt := extra a ha no
  have ne := p.edge.ne
  have cover : anchors H Q v ⊆ insert a (anchors G Q v) := by
    intro b hb
    by_cases yes : b ∈ anchors G Q v
    · exact mem_insert_of_mem yes
    · have := extra b hb yes
      exact mem_insert.mpr (.inl (by grind))
  have le := (card_le_card cover).trans (card_insert_le ..)
  refine ⟨le.trans (Nat.add_le_add_right old _),?_⟩
  intro _
  have := (mem_anchors.mp ha).1
  grind

theorem no_whole [Finite V] (q : Q ∈ eights P) : ¬ Q ⊆ X := by
  intro qx
  obtain ⟨qp,four⟩ := mem_filter.mp q
  have cl : CliqueOn H Q := fun u hu v hv ne =>
    (p.edge.adj _ (qx hu) _ (qx hv)).mpr (.inl (p.data.clique Q qp _ hu _ hv ne))
  have nf : X.card ≠ 5 := by
    intro size
    obtain ⟨v,hv,out⟩ := (ssubset_iff_of_subset qx).mp
      (ssubset_of_subset_of_ne qx (by intro eq; rw [eq] at four;omega))
    have sub : Q ⊆ anchors H Q v := fun u hu =>
      mem_anchors.mpr ⟨hu,p.critical.five_clique size _ hv _ (qx hu) (fun eq => out (eq.symm ▸ hu))⟩
    have le := (card_le_card sub).trans (p.contact_bound q qx hv out).1
    omega
  rcases p.ore.zero_contacts qx cl four p.budget_zero nf with ⟨v,hv,out,_,hi⟩ |
      ⟨u,v,ne,⟨hu,uo,_,a⟩,⟨hv,vo,_,b⟩,_⟩
  · have := (p.contact_bound q qx hv out).1
    omega
  · have := (p.contact_bound q qx hu uo).2 a
    have := (p.contact_bound q qx hv vo).2 b
    grind

end OneProjection
end BK9.V3.Static
