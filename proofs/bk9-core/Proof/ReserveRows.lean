import ContactRows

/-! # The common moving high and its candidate contact rows in XV §2 -/

namespace BK9.V3.ProtectedReduction
open Finset SimpleGraph HighLabels
variable {V : Type*} [DecidableEq V] {G K J : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel K.Adj] [DecidableRel J.Adj]
    {S R T : Finset V} {P : Finset (Finset V)} {t : V → Finset V} {m : V → V}
    {h j x : V} (p : ProtectedReduction G S P t m K R)
    (contact : LoneHighContact G S P)
include p contact

theorem common_moving (d : LowTriangle K R T h j) (xt : x ∈ T)
    (hx : x ∈ protectedSet G S P) (yh : G.Adj (m x) h) :
    ∀ v ∈ T ∩ protectedSet G S P, G.Adj (m v) h := by
  intro v hv
  obtain ⟨vt,vz⟩ := mem_inter.mp hv
  by_cases eq : x = v
  · exact eq ▸ yh
  have edge := p.mark_edge contact d hx vz eq xt vt
  have hh := (p.tips d).1
  exact p.labels.outside _ _ _ (p.label _ vz).2.1 (p.high_iff.mp hh).2.2 (p.label _ hx).2.1
    (p.label _ vz).2.2 (p.outside hh) (p.label _ hx).2.2
    (((p.support _).mp hh.1).2 _ vz).1.symm edge.symm yh.symm

theorem reserve_rows (d : LowTriangle K R T h j) (nonempty : (T ∩ protectedSet G S P).Nonempty)
    (inc : G ≤ J) (cap : ∀ v ∈ S, degIn J S v ≤ 5) :
    let Z := protectedSet G S P
    ∃ a b, ((a = h ∧ b = j) ∨ (a = j ∧ b = h)) ∧
      (∀ x ∈ T ∩ Z, G.Adj (m x) a) ∧
      ((T ∩ Z).card = 1 ∨ (T ∩ Z).card = 2) ∧
      let A := anchors G S a \ (T ∩ Z).image m
      A.card + (T ∩ Z).card = 5 ∧ T \ Z ⊆ A ∧ (A \ (T \ Z)).card = 2 ∧
      ¬ ∃ Q ⊆ A, J.IsNClique 3 Q := by
  obtain ⟨x,hx⟩ := nonempty
  obtain ⟨xt,xz⟩ := mem_inter.mp hx
  obtain ⟨u,ut,uo,_⟩ := p.unmarked_row contact d xz xt
  have small : (T ∩ protectedSet G S P).card = 1 ∨ (T ∩ protectedSet G S P).card = 2 := by
    have := card_pos.mpr (show (T ∩ protectedSet G S P).Nonempty from ⟨_,hx⟩)
    have := card_pos.mpr (show (T \ protectedSet G S P).Nonempty from ⟨u,mem_sdiff.mpr ⟨ut,uo⟩⟩)
    have := card_sdiff_add_card_inter T (protectedSet G S P)
    have := d.size
    omega
  rcases p.split_tips contact d xz xt with a | a
  · have all := p.common_moving contact d xt xz a.2
    exact ⟨h,j,.inl ⟨rfl,rfl⟩,all,small,p.contact_rows d ⟨_,hx⟩ all inc cap⟩
  · have all := p.common_moving contact d.swap xt xz a.2
    exact ⟨j,h,.inr ⟨rfl,rfl⟩,all,small,p.contact_rows d.swap ⟨_,hx⟩ all inc cap⟩

end BK9.V3.ProtectedReduction
