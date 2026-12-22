import MarkChoice

/-! # The one-mark and two-mark configurations of XV §2 -/

namespace BK9.V3
open Finset SimpleGraph HighLabels
variable {V : Type*} [DecidableEq V] {G K : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel K.Adj]
    {S R T : Finset V} {P : Finset (Finset V)} {t : V → Finset V} {m : V → V}
    {h j x u v : V}

namespace ProtectedReduction
variable (p : ProtectedReduction G S P t m K R) (contact : LoneHighContact G S P)
include p contact

theorem unmarked_row (d : LowTriangle K R T h j) (hx : x ∈ protectedSet G S P)
    (xt : x ∈ T) : ∃ u ∈ T, u ∉ protectedSet G S P ∧ G.Adj x u := by
  rcases p.split_tips contact d hx xt with a | a
  · exact p.protected_other contact d hx xt a.1
  · exact p.protected_other contact d.swap hx xt a.1

theorem third_unmarked (d : LowTriangle K R T h j) (hx : x ∈ protectedSet G S P)
    (hv : v ∈ protectedSet G S P) (ne : x ≠ v) (xt : x ∈ T) (vt : v ∈ T) :
    ∃ u ∈ T, u ∉ protectedSet G S P ∧ G.Adj x u ∧ G.Adj v u ∧ T = {x,v,u} := by
  obtain ⟨u,ut,un,xu⟩ := p.unmarked_row contact d hx xt
  have xu' : x ≠ u := xu.ne
  have vu : v ≠ u := fun eq => un (eq ▸ hv)
  have eq : T = {x,v,u} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset xt (insert_subset vt (singleton_subset_iff.mpr ut)))
    rw [card_eq_three.mpr ⟨x,v,u,ne,xu',vu,rfl⟩, d.size]
  obtain ⟨w,wt,wn,vw⟩ := p.unmarked_row contact d hv vt
  rw [eq, mem_insert, mem_insert, mem_singleton] at wt
  have same := (wt.resolve_left fun a => wn (a.symm ▸ hx)).resolve_left fun b => wn (b.symm ▸ hv)
  exact ⟨u,ut,un,xu,same ▸ vw,eq⟩

theorem mark_edge (d : LowTriangle K R T h j) (hx : x ∈ protectedSet G S P)
    (hv : v ∈ protectedSet G S P) (ne : x ≠ v) (xt : x ∈ T) (vt : v ∈ T) :
    G.Adj (m x) (m v) := by
  have excludes (a) (ha : a ∈ protectedSet G S P) (at' : a ∈ T)
      (b) (hb : b ∈ protectedSet G S P) (e : G.Adj a b) : False := by
    have outside {z} (hz : HighAt K R z) (az : G.Adj a z) : False := by
      have eq := contact _ ha _ _ (p.high_iff.mp hz).2.2 (p.outside hz)
        (mem_protected.mp hb).1 az e
      exact (p.high_iff.mp hz).2.1 (eq.symm ▸ hb)
    rcases p.split_tips contact d ha at' with z | z
    · exact outside (p.tips d).2 z.1
    · exact outside (p.tips d).1 z.1
  have mixed (a) (ha : a ∈ protectedSet G S P) (at' : a ∈ T)
      (b) (hb : b ∈ protectedSet G S P) (e : G.Adj a (m b)) : False := by
    have outside {z} (hz : HighAt K R z) (az : G.Adj a z) : False := by
      have eq := contact _ ha _ _ (p.high_iff.mp hz).2.2 (p.outside hz)
        (p.label _ hb).2.1 az e
      exact (((p.support _).mp hz.1).2 _ hb).1 eq
    rcases p.split_tips contact d ha at' with z | z
    · exact outside (p.tips d).2 z.1
    · exact outside (p.tips d).1 z.1
  obtain ⟨a,b,xa,vb,e⟩ := (p.lifts.edge _ (p.marks hx) _ (p.marks hv)).mp
    (d.clique _ xt _ vt ne)
  rcases xa with rfl | ⟨_,rfl⟩ <;> rcases vb with rfl | ⟨_,rfl⟩
  · exact (excludes _ hx xt _ hv e).elim
  · exact (mixed _ hx xt _ hv e).elim
  · exact (mixed _ hv vt _ hx e.symm).elim
  · exact e

theorem two_marks (d : LowTriangle K R T h j) (hx : x ∈ protectedSet G S P)
    (hv : v ∈ protectedSet G S P) (ne : x ≠ v) (xt : x ∈ T) (vt : v ∈ T) :
    G.Adj (m x) (m v) ∧ (∃ u ∈ T, u ∉ protectedSet G S P ∧ G.Adj x u ∧ G.Adj v u ∧
      T = {x,v,u}) ∧
    ((G.Adj x j ∧ G.Adj v j ∧ G.Adj (m x) h ∧ G.Adj (m v) h) ∨
     (G.Adj x h ∧ G.Adj v h ∧ G.Adj (m x) j ∧ G.Adj (m v) j)) := by
  have edge := p.mark_edge contact d hx hv ne xt vt
  have extend {a} (ha : HighAt K R a) (e : G.Adj (m x) a) : G.Adj (m v) a :=
    p.labels.outside _ _ _ (p.label _ hv).2.1 (p.high_iff.mp ha).2.2 (p.label _ hx).2.1
      (p.label _ hv).2.2 (p.outside ha) (p.label _ hx).2.2
      (((p.support _).mp ha.1).2 _ hv).1.symm edge.symm e.symm
  obtain ⟨hh,hj⟩ := p.tips d
  refine ⟨edge,p.third_unmarked contact d hx hv ne xt vt,?_⟩
  rcases p.split_tips contact d hx xt with a | a <;>
    rcases p.split_tips contact d hv vt with b | b
  · exact .inl ⟨a.1,b.1,a.2,b.2⟩
  · exact (p.moving_cannot_take_both hv hh hj d.ne d.missing (extend hh a.2) b.2).elim
  · exact (p.moving_cannot_take_both hv hh hj d.ne d.missing b.2 (extend hj a.2)).elim
  · exact .inr ⟨a.1,b.1,a.2,b.2⟩

end ProtectedReduction
end BK9.V3
