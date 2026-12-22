import Partition.MissingUse

/-! # A353 v2 VIII §3. A missing central occupant gives the second declaration test -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {p : Position V} {D I A K : Finset V}
  {l k : Lift V} {x y z v : V}

theorem Triangle.one_central (tri : Triangle G A K) (m : Reverse.Minimum G)
    (out : v ∉ A ∪ K) (center : A ∩ K = {x,y,z})
    (hit : x ∈ l.rows I) (e : G.Adj v x) : degIn G (l.rows I ∩ {x,y,z}) v = 1 := by
  have mem : x ∈ A ∩ K := by rw [center]; simp
  have off : v ∈ Tips.off A K := mem_sdiff.mpr ⟨mem_univ _,out⟩
  have only := ((Tips.triangle_wings m tri.five tri.six tri.three tri.small).2.1 x mem).2 v
    (mem_anchors.mpr ⟨off,e.symm⟩)
  have eq : anchors G (l.rows I ∩ {x,y,z}) v = {x} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr
      (mem_anchors.mpr ⟨mem_inter.mpr ⟨hit,by simp⟩,e⟩))
    intro u hu
    obtain ⟨row,edge⟩ := mem_anchors.mp hu
    have inBoth := (mem_inter.mp row).2
    rw [← center] at inBoth
    rw [← only]
    exact mem_anchors.mpr ⟨mem_union_left _ (mem_inter.mp inBoth).1,edge⟩
  rw [degIn,eq,card_singleton]

theorem Stage.double_test (g : Stage G p D l) (m : Reverse.Minimum G)
    (path : ReflTransGen (Transit G p D) l k) (use : Histories.TwoUse G D k I x y z)
    (unc : ¬ CountedFour G l.state.B (l.rows I))
    (vh : v ∈ l.state.H) (off : Off l.state.right v)
    (hit : x ∈ l.rows I) (e : G.Adj v x) :
    Histories.Test G p D l I v ∧ (actualRows G p D l I).card ≤ 5 := by
  obtain ⟨i,R,w,lab,xr,d⟩ := use.pair
  obtain ⟨J,W,crit,hx,dec,hi⟩ := use.high
  have t := g.reached m path
  have c : CaseTwo G k.state.flip i x y z R :=
    ⟨⟨t.tied.filled.flip,⟨J,W,crit.enlarge sdiff_subset,hx,dec,hi⟩,⟨w,lab⟩,xr⟩,d⟩
  have now := (g.tied.stable m).toGood
  have later := (t.tied.stable m).toGood
  have b := (c.bond m later use.row).reached m t (g.terminal _ path)
  have sub : actualRows G p D l I ⊆ insert x (k.rows I) :=
    fun _ h => b.left.le (b.node.support m h)
  refine ⟨two_test m g path use unc ?_,(card_le_card sub).trans b.five.card_eq.le⟩
  obtain ⟨Q,u,old,_⟩ := b.right
  have out : v ∉ insert x (k.rows I) ∪ insert z (insert y R) := by
    rw [← b.cover now old]
    intro h
    exact disjoint_right.mp now.primary.disj vh (b.node.sub
      ((mem_union.mp h).resolve_right (off _ _ _ old)))
  rw [use.row] at out
  have key := d.inter
  rw [ite_eq_left (show z ∈ anchors G k.state.B x from c.active.opposite later.flip d.sp)] at key
  exact (c.triangle m later.flip).one_central m out key hit e

end BK9.V3.Partition
