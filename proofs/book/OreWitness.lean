import OreSlack

/-! # From the release relation to a single possible slack vertex -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

variable {A B L U : Finset V} {a c : V} {F : SimpleGraph V} [DecidableRel F.Adj]


noncomputable def slack (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V)
    (J : SimpleGraph V) [DecidableRel J.Adj] (W : Finset V) := by
  classical
  exact (lowPart J 4 W).filter (Release G X)

variable (m : Reverse.Minimum G) (cur : (P.chosen G r).current K s)
    (j : Witness G (s b) J W)
include m cur j

theorem capJ : ∀ u ∈ W, degIn J W u ≤ 5 :=
  fun _ h => (card_le_card (j.anchors_le _)).trans (j.upper (cur.1.1.1 b).1 (m.degree_le _) h)

theorem release_high (hi : HighAt J W x) : Release G (s b) x :=
  ⟨j.sub hi.1,(j.saturated (cur.1.1.1 b).1 (m.degree_le _) hi.1 hi.2.ge).1⟩

theorem high_edge (hi : HighAt J W x) (vs : v ∈ s b) (e : G.Adj x v) : J.Adj x v :=
  (mem_anchors.mp ((j.saturated (cur.1.1.1 b).1 (m.degree_le _) hi.1 hi.2.ge).2.2.1.ge
    (mem_anchors.mpr ⟨vs,e⟩))).2

variable (sel : P.Selected G r K)
include sel

omit j in
theorem link (rx : Release G (s b) x) (ry : Release G (s b) y) (rv : Release G (s b) v)
    (ne : x ≠ y) (vx : G.Adj v x) (vy : G.Adj v y) : G.Adj x y := by
  apply release_sees m sel cur.1.1 rx y _ ne.symm
  rw [← sel.separated.common s cur b v x rv rx vx,sel.separated.common s cur b v y rv ry vy]
  exact mem_carrier.mpr (.inr fun _ h => (mem_anchors.mp h).2)

theorem clusters : HighClusters J W := by
  intro x y v hx hy hv ne xv yv
  exact high_edge m cur j hx (j.sub hy.1) (link m cur sel (release_high m cur j hx)
    (release_high m cur j hy) (release_high m cur j hv) ne (j.edges xv).symm (j.edges yv).symm)

theorem eligible_low (h : v ∈ slack G (s b) J W) : Eligible J W v := by
  classical
  obtain ⟨low,rv⟩ := mem_filter.mp h
  refine ⟨low,?_,?_⟩
  · intro a c ha hc va ac
    have ne : c ≠ v := by
      intro eq
      subst c
      exact (by have := hc.2; have := (mem_filter.mp low).2; omega)
    exact (high_edge m cur j hc rv.1 (link m cur sel (release_high m cur j hc) rv
      (release_high m cur j ha) ne (j.edges ac) (j.edges va).symm)).symm
  intro a c ha hc ne va vc
  exact high_edge m cur j ha (j.sub hc.1) (link m cur sel (release_high m cur j ha)
    (release_high m cur j hc) rv ne (j.edges va) (j.edges vc))

theorem ore_slack (ore : FiveOreOn J W) (big : 9 < W.card) :
    (slack G (s b) J W).card ≤ 1 := by
  have cl := clusters m cur j sel
  have l := ore.low_split j.critical (capJ m cur j) cl.covered
  exact card_le_one.mpr fun _ hv _ hu => unique_low l cl big
    (eligible_low m cur j sel hv) (eligible_low m cur j sel hu)

omit sel in
theorem induced_of_slack (one : (slack G (s b) J W).card ≤ 1)
    (vw : v ∈ W) (uw : u ∈ W) (e : G.Adj v u) : J.Adj v u := by
  classical
  by_contra miss
  have both {a c} (ha : a ∈ W) (hc : c ∈ W) (ac : G.Adj a c) (no : ¬ J.Adj a c) :
      a ∈ slack G (s b) J W := by
    have om := j.omitted (cur.1.1.1 b).1 (m.degree_le _) ha hc ac no
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨ha,om.1⟩,j.sub ha,om.2.2.1⟩
  exact e.ne (card_le_one.mp one _ (both vw uw e miss) _ (both uw vw e.symm (fun a => miss a.symm)))

theorem ore_triangle_fixed (d : LowTriangle J W T x y) (vt : v ∈ T) :
    v ∈ fixed G s b ∧ v ∉ slack G (s b) J W ∧ degIn G W v = 4 := by
  classical
  have low := d.low vt
  have out : v ∉ slack G (s b) J W := fun h =>
    (mem_sdiff.mp ((eligible_low m cur j sel h).outside d j.critical (capJ m cur j))).2
      (mem_insert_of_mem (mem_insert_of_mem vt))
  have vw := (mem_filter.mp low).1
  have f : v ∈ fixed G s b := mem_filter.mpr ⟨j.sub vw,
    fun rv => out (mem_filter.mpr ⟨low,rv⟩)⟩
  obtain ⟨deg,eq⟩ := fixed_low m cur.1.1.1 j vw f
  exact ⟨f,out,(congrArg Finset.card eq).symm.trans deg⟩

#print axioms ore_slack
#print axioms ore_triangle_fixed
end ThreeEdges.Support.Policy
