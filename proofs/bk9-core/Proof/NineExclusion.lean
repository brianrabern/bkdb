import NineGroups

/-! # IX §3. The order-nine projection is impossible by the low Gallai property -/

namespace BK9.V3.Static
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Finite V] {G H : SimpleGraph V}
variable [DecidableRel G.Adj] {S X Q : Finset V} {P : Finset (Finset V)} {x y u v : V}

namespace Nine
variable (p : Nine G S P H X x y)
include p

theorem received (lo : u ∈ lowPart G 4 S) : receipts G S P u = 2 := by
  have z := zero_charge (p.nine_charge p.size).2.2.1 lo
  have := p.data.low_charge lo
  omega

/-- Retained grouped lows have used all four incidences on their group
and their two exterior high neighbours. -/
theorem grouped (q : Q ∈ P) (uq : u ∈ Q) (lo : u ∈ X ∩ lowPart G 4 S)
    (vs : v ∈ S) (out : v ∉ Q) (e : G.Adj u v) : v ∈ highs G S := by
  obtain ⟨ux,low⟩ := mem_inter.mp lo
  have n := (p.met_group q ⟨u,mem_inter.mpr ⟨uq,ux⟩⟩).2
  have d := (p.data.clique Q q).degIn_add_one uq
  have add := degIn_union (G := G) (disjoint_sdiff (s := Q) (t := S)) u
  rw [union_sdiff_of_subset (p.data.support Q q),(mem_filter.mp low).2] at add
  have sub : anchors (exterior G P) (highs G S) u ⊆ anchors G (S \ Q) u := by
    intro w hw
    obtain ⟨hi,edge⟩ := mem_anchors.mp hw
    have no : w ∉ Q := by rw [← p.data.group_eq q uq]; exact edge.2
    exact mem_anchors.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp hi).1,no⟩,edge.1⟩
  have eq := eq_of_subset_of_card_le sub (show degIn G (S \ Q) u ≤ receipts G S P u by
    rw [p.received low]; omega)
  have a : v ∈ anchors G (S \ Q) u := mem_anchors.mpr ⟨mem_sdiff.mpr ⟨vs,out⟩,e⟩
  rw [← eq] at a
  exact (mem_anchors.mp a).1

theorem regular (v) (hv : v ∈ ungrouped X P) : degIn G (ungrouped X P) v = 2 := by
  have k := p.ungrouped_low hv
  obtain ⟨vx,lo⟩ := mem_inter.mp k
  have high : degIn G (highs G S) v = 2 := by
    have eq : anchors G (highs G S) v = anchors (exterior G P) (highs G S) v := by
      ext u
      rw [mem_anchors,mem_anchors]
      change _ ↔ u ∈ highs G S ∧ G.Adj v u ∧ u ∉ group P v
      simp [(mem_filter.mp hv).2]
    rw [degIn,eq]
    exact p.received lo
  have add := degIn_union (G := G) (StaticCore.high_low (G := G) (S := S)) v
  rw [p.data.partition,high,(mem_filter.mp lo).2] at add
  have same : anchors G (ungrouped X P) v = anchors G (lowPart G 4 S) v := by
    ext u
    rw [mem_anchors,mem_anchors]
    refine ⟨fun h => ⟨(mem_inter.mp (p.ungrouped_low h.1)).2,h.2⟩,?_⟩
    rintro ⟨low,e⟩
    have ux := p.toProjection.closed v k u (mem_filter.mp low).1 e
    refine ⟨ungrouped_iff.mpr ⟨ux,?_⟩,e⟩
    intro Q q uq
    have hi := p.grouped q uq (mem_inter.mpr ⟨ux,low⟩) (p.sub.1 vx)
      ((ungrouped_iff.mp hv).2 Q q) e.symm
    exact disjoint_left.mp StaticCore.high_low hi lo
  rw [degIn,same]
  change degIn G (lowPart G 4 S) v = 2
  omega

end Nine

omit [Finite V] in
theorem regular_odd (crit : CriticalOn G S) (low : Q ⊆ lowPart G 4 S) (ne : Q.Nonempty)
    (reg : ∀ u ∈ Q, degIn G Q u = 2) (conn : ConnOn G Q) : 3 ≤ Q.card ∧ Odd Q.card := by
  obtain ⟨a,ha⟩ := ne
  rcases crit.low_gallai Q low (two_regular conn reg) with cl | cy
  · have n := cl.degIn_add_one ha
    rw [reg _ ha] at n
    exact ⟨n.le,⟨1,n.symm⟩⟩
  · exact ⟨cy.2.1,cy.1⟩

omit [Finite V] in
theorem regular_small (crit : CriticalOn G S) (low : Q ⊆ lowPart G 4 S) (ne : Q.Nonempty)
    (reg : ∀ u ∈ Q, degIn G Q u = 2) (size : Q.card ≤ 4) : Q.card = 3 := by
  obtain ⟨u,hu⟩ := ne
  obtain ⟨C,p,uc⟩ := component_exists G hu
  have large {A} (p : Component G Q A) : 3 ≤ A.card ∧ Odd A.card :=
    regular_odd crit (p.sub.trans low) p.nonempty
      (fun v hv => (p.degree hv).trans (reg _ (p.sub hv))) p.conn
  obtain ⟨lo,k,odd⟩ := large p
  have eq : Q = C := by
    refine Subset.antisymm ?_ p.sub
    intro v hv
    by_contra no
    obtain ⟨D,d,vd⟩ := component_exists G hv
    have dis : Disjoint C D := Finset.disjoint_left.mpr (fun w wc wd =>
      no ((d.unique p wd wc) ▸ vd))
    have := (large d).1
    have n := card_le_card (union_subset p.sub d.sub)
    rw [card_union_of_disjoint dis] at n
    omega
  rw [eq] at size ⊢
  omega

theorem Nine.impossible (p : Nine G S P H X x y) : False := by
  have := p.ungrouped_size
  have three := regular_small p.data.critical (p.ungrouped_low.trans inter_subset_right)
    (card_pos.mp (by omega)) p.regular (by omega)
  omega

theorem OneProjection.impossible (p : OneProjection G S P H X x y)
    (outside : (smallHighs G S P).card = 0 → OneProjection.ExternalPair G S P X x y)
    (notips : 0 < (smallHighs G S P).card → ∀ T, ¬ LowTriangle G S T x y) :
    False := by
  rcases p.cases_order.2 with ⟨five,_⟩ | ⟨nine,_⟩
  · by_cases zero : (smallHighs G S P).card = 0
    · exact p.no_five (outside zero) zero five
    · exact notips (by omega) _ (p.five_triangle five)
  · have zero := (p.nine_charge nine).2.1
    exact Nine.impossible ⟨p,nine,outside zero⟩

end BK9.V3.Static
