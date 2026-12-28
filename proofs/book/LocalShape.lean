import BoardWitness
import PairDegrees

/-! # From the original witness to the full board reduction -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

open Relation
variable {t : Sides V} {h : P.State G r K}


structure LocalShape (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Sides V) (b : Bool) (J : SimpleGraph V) [DecidableRel J.Adj] (W : Finset V) where
  C : Census V
  same : C.vertices = W
  lows : C.low = lowPart J 4 W
  live : ∀ x ∈ C.high, P.Live G s b J W x
  shape : ∀ pick : V → Finset V,
    (∀ x ∈ C.high, (pick x).card = 2 ∧ pick x ⊆ C.low ∧ ∀ z ∈ pick x, J.Adj x z) →
    ({C with pick := pick} : Census V).Shape J
  triangles : C.once ∪ C.twice ⊆ W ∩ fixed G s b

/- The four interior vertices each see at most one high. An endpoint
can pay its two marks here without being allowed to move. -/
omit [Fintype V] in
theorem four_marks (h : CriticalOn J W) (cap : ∀ u ∈ W, degIn J W u ≤ 5)
    (endpt : Detachable J W x) :
    ∃ T ⊆ lowPart J 4 W, T.card = 4 ∧ degIn J T x = 2 ∧
      ∀ v ∈ T, degIn J (W \ lowPart J 4 W) v ≤ 1 := by
  classical
  obtain ⟨y,L,T,p,four⟩ := endpt
  have low : T ⊆ lowPart J 4 W := fun v hv =>
    mem_filter.mpr ⟨p.rsub hv,interior_low h cap _ ⟨_,_,_,_,p,four,hv⟩⟩
  refine ⟨T,low,four,(boundary_count h p (cap _ p.hx) (cap _ p.hy)).2.2.1,?_⟩
  have size : (insert x T).card = 5 := by rw [card_insert_of_notMem p.x_not,four]
  have cl := (p.split_critical h).five_clique size
  intro v hv
  have many : #(T.erase v) ≤ degIn J (lowPart J 4 W) v := by
    apply card_le_card
    intro u hu
    obtain ⟨d,m⟩ := mem_erase.mp hu
    exact mem_anchors.mpr ⟨low m,((p.ore_join h).interior v hv u m).mp
      (cl _ (mem_insert_of_mem hv) _ (mem_insert_of_mem m) d.symm)⟩
  rw [card_erase_of_mem hv,four] at many
  have total := degIn_union (G := J) (disjoint_sdiff (s := lowPart J 4 W) (t := W)) v
  rw [union_sdiff_of_subset (show lowPart J 4 W ⊆ W from filter_subset ..),interior_low h cap v ⟨_,_,_,_,p,four,hv⟩] at total
  omega

namespace Layout.Report
variable {l : P.Layout G r K b h} (j : l.Report)
    (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) h.val)
include m sel sink

theorem reduce (d : P.LocalShape G j.pos.state.val b j.graph j.vertices) :
    Nonempty (ThreeEdges.Reduction l.board G j) := by
  classical
  have c := j.pos.state.property.1.1.1
  have cap (v) (vw : v ∈ j.vertices) :=
    (card_le_card (j.witness.anchors_le v)).trans (j.witness.upper (c b).1 (m.degree_le _) vw)
  have give (x) (hx : x ∈ d.C.high) :
      ∃ D T, (#T = 2 ∧ T ⊆ d.C.low ∧ ∀ v ∈ T, j.graph.Adj x v) ∧
        ((∃ U ⊆ d.C.low, #U = 4 ∧ T ⊆ U ∧ ∀ v ∈ U, d.C.Thin j.graph v) ∨
          l.board.active j D x ∧ ∀ z ∈ T, l.board.Pick G D x z) := by
    by_cases e : Detachable j.graph j.vertices x
    · obtain ⟨U,sub,size,two,few⟩ := four_marks j.witness.critical cap e
      rw [← d.lows] at sub
      have inc : anchors j.graph U x ⊆ U := fun _ h => (mem_anchors.mp h).1
      refine ⟨∅,anchors j.graph U x,⟨two,inc.trans sub,fun _ h => (mem_anchors.mp h).2⟩,
        .inl ⟨U,sub,size,inc,?_⟩⟩
      unfold Census.Thin
      rwa [d.same,d.lows]
    obtain ⟨D,T,a,g,z⟩ := j.choices m sel sink (d.live x hx) e
    refine ⟨D,T,⟨g.1,?_,fun v k => (g.2 v k).2.2.1⟩,.inr ⟨a,z⟩⟩
    rw [d.lows]
    exact fun v k => mem_filter.mpr ⟨(g.2 v k).2.1,(g.2 v k).2.2.2⟩
  choose! key pick data mark using give
  let C : Census V := {d.C with pick := pick}
  have eq := fixed_eq m sel sink j.pos.path
  have fixed_now {v} (f : v ∈ l.board.fixed) : v ∈ fixed G j.pos.state.val b :=
    eq.ge f
  have same : C.vertices = j.vertices := d.same
  have shape : C.Shape j.graph := d.shape pick data
  refine ⟨⟨C,j.graph,j.dec,shape,key,mark,?_,?_,same,?_,?_⟩⟩
  · exact fun _ hz => eq.le (mem_inter.mp (d.triangles hz)).2
  · intro T ht v vt w wt _ k _
    have tri := shape.triangles T (mem_union_left _ ht)
    have cl : G.IsNClique 3 T :=
      ⟨fun _ a _ b ne => j.witness.edges (tri.2.2 a b ne),tri.2.1⟩
    have f : T ⊆ fixed G k.pos.state.val b := by
      rw [fixed_eq m sel sink k.pos.path,← eq]
      exact fun z zt => (mem_inter.mp (d.triangles
        (mem_union_left _ (mem_biUnion.mpr ⟨T,ht,zt⟩)))).2
    exact ⟨fixed_triangle m k.pos.state.property.1.1.1 k.witness cl f vt wt,
      fixed_triangle m k.pos.state.property.1.1.1 k.witness cl f wt vt⟩
  · intro v hv w hw e miss
    have vw := same.le hv
    have om := j.witness.omitted (c b).1 (m.degree_le _) vw (same.le hw) e miss
    refine ⟨?_,fun f => (mem_filter.mp (fixed_now f)).2 ⟨j.witness.sub vw,om.2.2.1⟩⟩
    change v ∈ d.C.low
    rw [d.lows]
    exact mem_filter.mpr ⟨vw,om.1⟩
  intro x hx act
  apply j.exchange_walk m sel sink act
  intro v vw rv out
  have no : v ∉ C.low := fun low => out (mem_sdiff.mpr
    ⟨low,fun f => (mem_filter.mp (fixed_now f)).2 rv⟩)
  have hi := shape.other v (mem_sdiff.mpr ⟨same.ge vw,no⟩)
  rw [same] at hi
  exact hi.ge.trans (card_le_card (j.witness.anchors_le v))

#print axioms reduce
end Layout.Report
end ThreeEdges.Support.Policy
