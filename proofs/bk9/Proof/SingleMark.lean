import MarkGeometry

/-! # Expanding a single mark in a terminal triangle -/

namespace BK9.V3.ProtectedReduction
open Finset SimpleGraph HighLabels
variable {V : Type*} [DecidableEq V] {G K : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel K.Adj]
    {S R T : Finset V} {P : Finset (Finset V)} {t : V → Finset V} {m : V → V}
    {h j x u v : V}
    (p : ProtectedReduction G S P t m K R)
include p

theorem unmarked_link (hx : x ∈ protectedSet G S P) (ur : u ∈ R)
    (un : u ∉ protectedSet G S P) (edge : K.Adj x u) :
    (G.Adj x u ∧ ¬ G.Adj (m x) u) ∨ (G.Adj (m x) u ∧ ¬ G.Adj x u) := by
  have adj : u ∈ anchors K R x := mem_anchors.mpr ⟨ur,edge⟩
  have sep : u ∈ tipContacts G (protectedSet G S P) m R x →
      u ∉ tipContacts G (protectedSet G S P) m R (m x) := fun hu => Finset.disjoint_left.mp (p.separate hx) hu
  rw [p.mark_contacts hx,mem_union] at adj
  simp only [tipContacts,mem_filter,un,ur,false_and,or_false,true_and] at adj sep
  exact adj.elim (fun e => .inl ⟨e,sep e⟩) (fun e => .inr ⟨e,fun g => sep g e⟩)

theorem single_oriented (contact : LoneHighContact G S P) (d : LowTriangle K R T h j)
    (hx : x ∈ protectedSet G S P) (xt : x ∈ T)
    (only : ∀ z ∈ T, z ∈ protectedSet G S P → z = x)
    (xj : G.Adj x j) :
    ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ u ∉ protectedSet G S P ∧ v ∉ protectedSet G S P ∧
      G.Adj x u ∧ G.Adj (m x) v ∧ T = {x,u,v} := by
  obtain ⟨u,ut,un,xu⟩ := p.protected_other contact d hx xt xj
  have pair : ({x,u} : Finset V).card = 2 := card_pair xu.ne
  obtain ⟨v,vt,out⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,u} : Finset V).card < T.card by rw [d.size,pair]; decide)
  simp only [mem_insert,mem_singleton,not_or] at out
  have vn : v ∉ protectedSet G S P := fun vz => out.1 (only _ vt vz)
  have eq : T = {x,u,v} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset xt (insert_subset ut (singleton_subset_iff.mpr vt)))
    rw [card_eq_three.mpr ⟨x,u,v,xu.ne,(Ne.symm out.1),(Ne.symm out.2),rfl⟩,d.size]
  have vr := (mem_filter.mp (d.low vt)).1
  have ur := (mem_filter.mp (d.low ut)).1
  have d2 := (p.two_two hx).1
  refine ⟨u,ut,v,vt,(Ne.symm out.2),un,vn,xu,?_,eq⟩
  rcases p.unmarked_link hx vr vn (d.clique _ xt _ vt (Ne.symm out.1)) with ⟨xv,_⟩ | ⟨yv,_⟩
  · have inc : ({j,u,v} : Finset V) ⊆ tipContacts G (protectedSet G S P) m R x :=
      insert_subset (mem_tipContacts.mpr ⟨d.hy,_,.inl rfl,xj⟩)
        (insert_subset (mem_tipContacts.mpr ⟨ur,_,.inl rfl,xu⟩)
          (singleton_subset_iff.mpr (mem_tipContacts.mpr ⟨vr,_,.inl rfl,xv⟩)))
    have le := card_le_card inc
    rw [card_eq_three.mpr ⟨j,u,v,(d.second _ ut).ne,(d.second _ vt).ne,(Ne.symm out.2),rfl⟩,d2] at le
    omega
  · exact yv

theorem one_mark (contact : LoneHighContact G S P) (d : LowTriangle K R T h j)
    (hx : x ∈ protectedSet G S P) (xt : x ∈ T)
    (only : ∀ z ∈ T, z ∈ protectedSet G S P → z = x) :
    ∃ a b, ((a = h ∧ b = j) ∨ (a = j ∧ b = h)) ∧ G.Adj x b ∧ G.Adj (m x) a ∧
      ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ u ∉ protectedSet G S P ∧ v ∉ protectedSet G S P ∧
        G.Adj x u ∧ G.Adj (m x) v ∧ T = {x,u,v} := by
  rcases p.split_tips contact d hx xt with ⟨xj,yh⟩ | ⟨xh,yj⟩
  · exact ⟨h,j,.inl ⟨rfl,rfl⟩,xj,yh,p.single_oriented contact d hx xt only xj⟩
  · exact ⟨j,h,.inr ⟨rfl,rfl⟩,xh,yj,p.single_oriented contact d.swap hx xt only xh⟩

end BK9.V3.ProtectedReduction
