import Partition.MovingCarrier

/-! # A353 v2 VIII §5. Four B positions and at most two ordinary H positions -/

namespace BK9.V3.Partition
open Finset Relation Static HighLabels

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {p : Position V} {D I W X : Finset V}
  {l k n : Lift V} {x y : V}

theorem Stage.carrier_four (g : Stage G p D k) (m : Reverse.Minimum G) (f : FourIndex G k I) :
    movingCarrier G k I \ k.state.H = k.rows I := by
  have a := (g.tied.stable m).primary
  ext v
  rw [mem_sdiff,mem_movingCarrier]
  constructor
  · rintro ⟨⟨mem,_⟩,out⟩
    exact mem.resolve_right fun full => a.left _
      (insert_subset ((g.tied.filled v).resolve_right out) f.sub) (f.four.insert full)
  exact fun h => ⟨⟨.inl h,g.off_B m (f.sub h)⟩,disjoint_left.mp a.disj (f.sub h)⟩

theorem Joint.carrier_current (j : Joint G p D l k) (m : Reverse.Minimum G)
    (w : Witness G (k.state.H \ D) J W) (hx : x ∈ movingHighs k.state J W)
    (eq : k.rows I = anchors G k.state.B x) :
    movingCarrier G l I = movingCarrier G k I :=
  j.stage.carrier_eq m ((j.moving_index m w hx eq).1.index m j.stage)
    eq (off_high_iff.mp (mem_movingHighs.mp hx)).2 j.back .refl

theorem Joint.carrier_small (j : Joint G p D l k) (m : Reverse.Minimum G)
    (d : Descent G J k.state D W) (hx : x ∈ movingHighs k.state J W)
    (eq : k.rows I = anchors G k.state.B x) (small : ¬ Large G x) :
    (movingCarrier G l I).card ≤ 6 := by
  rw [j.carrier_current m d.witness hx eq]
  have f := (j.moving_index m d.witness hx eq).1.index m j.stage
  have hi := (mem_movingHighs.mp hx).1
  have size := d.size x hi
  have sub : movingCarrier G k I ∩ k.state.H ⊆ highGroup G k.state.B x := by
    intro u hu
    obtain ⟨mem,own⟩ := mem_inter.mp hu
    apply mem_completions.mpr
    rw [← eq]
    exact (mem_movingCarrier.mp mem).1.resolve_left fun h =>
      disjoint_left.mp (j.stage.tied.stable m).primary.disj (f.sub h) own
  have count := card_sdiff_add_card_inter (movingCarrier G k I) k.state.H
  rw [j.stage.carrier_four m f,f.four.card_eq] at count
  by_cases three : (highGroup G k.state.B x).card = 3
  · obtain ⟨_,u,mem,_,on,_⟩ := (d.witness.enlarge sdiff_subset).nonlarge_three
      m j.stage.tied hi.1 hi.2.ge small three
    have strict := card_lt_card ((ssubset_iff_of_subset sub).mpr
      ⟨u,mem,fun h => on (mem_movingCarrier.mp (mem_inter.mp h).1).2⟩)
    omega
  have := card_le_card sub
  omega

theorem Joint.carrier_seven (j : Joint G p D l k) (m : Reverse.Minimum G)
    (w : Witness G (k.state.H \ D) J W) (hx : x ∈ movingHighs k.state J W)
    (eq : k.rows I = anchors G k.state.B x) (c : CompleteClass G X) (xx : x ∈ X) :
    movingCarrier G l I = X := by
  rw [j.carrier_current m w hx eq]
  obtain ⟨_,_,_,_,a⟩ := j.moving_index m w hx eq
  have e := (a.wide m).effect m
  have sub := c.includes_support m j.stage.tied xx e.own e.saves
  rw [← eq] at sub
  refine Subset.antisymm (fun _ h => sub (mem_movingCarrier.mp h).1) ?_
  intro u hu
  refine mem_movingCarrier.mpr ⟨?_,(c.large hu).off m (j.stage.tied.stable m).right⟩
  by_cases mem : u ∈ k.rows I
  · exact .inl mem
  exact .inr fun v hv => c.clique hu (sub (.inl hv)) (fun h => mem (h.symm ▸ hv))

end BK9.V3.Partition
