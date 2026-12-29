import BlankPacking

/-! # Distinct blanks have disjoint neighbourhoods in the entire graph -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {K : Holds V} {Y : Finset V} {x y : V}

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (p : P.BestPaint G r K s b Y) (pack : Packed G (s b) (s b \ Y))
    (hx : x ∈ s b \ Y) (hy : y ∈ s b \ Y) (ne : x ≠ y)
include m sel p pack hx hy ne

theorem Packed.distance {z : V} (xz : G.Adj x z) (yz : G.Adj y z) : False := by
  classical
  have rx := p.release hx m sel
  have ry := p.release hy m sel
  have no := pack.independent sdiff_subset hx hy
  have cs := p.cur.1.1.1
  have eq : anchors G (s (!b)) x = anchors G (s (!b)) y := by
    rcases (cs b).2 z with zs | zs
    · by_cases rz : Release G (s b) z
      · exact (sel.separated.common s p.cur b x z rx rz xz).trans
          (sel.separated.common s p.cur b y z ry rz yz).symm
      have fix : z ∈ fixed G s b := mem_filter.mpr ⟨zs,rz⟩
      have conn : ConnOn G {z} := by
        intro i hi j hj
        rw [mem_singleton.mp hi,mem_singleton.mp hj]
      exact (ne (pack.unique m sel p (singleton_subset_iff.mpr fix) conn hx hy
        (mem_singleton_self z) (mem_singleton_self z) xz yz)).elim
    have f := rx.face m cs
    exact (cs b).1.opp_coincide m.degree_le ry.1 ry.2 f.sub f.four
      (mem_anchors.mpr ⟨zs,xz⟩) yz
  apply no
  apply release_sees m sel p.cur.1.1 rx y _ ne.symm
  rw [eq]
  exact mem_carrier.mpr (.inr fun _ k => (mem_anchors.mp k).2)

theorem Packed.disjoint_rows :
    Disjoint (releaseGroup G (s b) x ∪ anchors G (s (!b)) x)
      (releaseGroup G (s b) y ∪ anchors G (s (!b)) y) := by
  classical
  have all (u v) (h : v ∈ releaseGroup G (s b) u ∪ anchors G (s (!b)) u) :
      v = u ∨ G.Adj u v := by
    rcases mem_union.mp h with k|k
    · exact (mem_filter.mp k).2.2
    exact .inr (mem_anchors.mp k).2
  apply Finset.disjoint_left.mpr
  intro v h k
  have no := pack.independent sdiff_subset hx hy
  rcases all x v h with e|a <;> rcases all y v k with f|d
  · exact ne (e.symm.trans f)
  · exact no (e ▸ d.symm)
  · exact no (f ▸ a)
  exact pack.distance m sel p hx hy ne a d

#print axioms Packed.distance
#print axioms Packed.disjoint_rows
end ThreeEdges.Support.Policy
