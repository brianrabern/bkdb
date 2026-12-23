import HighClusters

/-! # Only the first terminal triangle can be split -/

namespace BK9.V3.LowTriangle
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S T : Finset V} {x y z v : V}
    (d : LowTriangle G S T x y)
include d

theorem high_neighbor_of_triangle (zt : z ∈ T) (hv : HighAt G S v) (e : G.Adj z v) :
    v = x ∨ v = y := by
  have mem : v ∈ anchors G S z := mem_anchors.mpr ⟨hv.1,e⟩
  rw [d.neighbors zt] at mem
  have inc := (mem_erase.mp mem).2
  simp only [mem_insert] at inc
  exact inc.imp_right fun i => i.resolve_right fun vt => by
    have := (mem_filter.mp (d.low vt)).2
    have := hv.2
    omega

theorem tip_isolated (zt : z ∈ T) (closed : ClosedAt G S z) (hx : HighAt G S x)
    (hv : HighAt G S v) : ¬ G.Adj x v := by
  intro e
  have hit := closed _ _ hx hv (d.first _ zt).symm e
  have eq := (d.high_neighbor_of_triangle zt hv hit).resolve_left e.ne.symm
  exact d.missing (eq ▸ e)

theorem closed_order [Finite V] (h : CriticalOn G S) (l : LowSplitOn G S)
    (cap : ∀ v ∈ S, degIn G S v ≤ 5) (cl : HighClusters G S)
    (zt : z ∈ T) (closed : ClosedAt G S z) : S.card = 9 := by
  classical
  have child := (d.ore_reduce h l.ore).low_split (d.critical h) (d.cap h cap)
    (d.cluster_reduce h cap cl).covered
  have size : (insert x (rest S T x y)).card = 5 := by
    by_contra ne
    have low := (d.degrees h (cap _ d.hx) (cap _ d.hy)).2.2.2.2.1
    obtain ⟨v,hv,e⟩ := child.low_sees_high ne x (mem_filter.mpr ⟨mem_insert_self ..,low⟩)
    obtain ⟨vr,vh⟩ := (d.reduced_high h cap).mp hv
    obtain ⟨hx,hy⟩ := d.tip_high h cap
    rcases ((d.reverse_join h).split _ vr).mp e with a | a
    · exact d.tip_isolated zt closed hx vh a
    · exact d.swap.tip_isolated zt closed hy vh a
  rw [d.size_reduction h,size]

/-- In a nine-vertex terminal graph every other vertex besides the tips
is low. -/
theorem nine_high (h : CriticalOn G S) (size : S.card = 9)
    (hv : HighAt G S v) : v = x ∨ v = y := by
  classical
  rcases d.high_cases hv with a | a | vr
  · exact .inl a
  · exact .inr a
  have eq := (d.reverse_join h).deg_split_interior vr
  have lt := degIn_card (G := reduced G S T x y) (show v ∈ insert x (rest S T x y) from mem_insert_of_mem vr)
  have := d.size_reduction h
  have := hv.2
  omega

end BK9.V3.LowTriangle
