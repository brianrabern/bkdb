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


end ProtectedReduction
end BK9.V3
