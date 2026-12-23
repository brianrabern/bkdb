import Partition.Representative
import HistoriesTerminal

/-! # A353 v2 VII §§3–4. Current declaration indices and their separate paths to uses -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {p : Position V} {D I : Finset V} {l k : Lift V} {x y z : V}

theorem two_at_index (m : Reverse.Minimum G) (g : Stage G p D l)
    (path : ReflTransGen (Transit G p D) l k) (a : Histories.TwoUse G D k I x y z) :
    (l.rows I ∩ {x,y,z}).card = 2 := by
  obtain ⟨i,R,w,lab,xr,d⟩ := a.pair
  obtain ⟨J,W,crit,hx,dec,hi⟩ := a.high
  have t := g.reached m path
  have c : CaseTwo G k.state.flip i x y z R :=
    ⟨⟨t.tied.filled.flip,⟨J,W,crit.enlarge sdiff_subset,hx,dec,hi⟩,⟨w,lab⟩,xr⟩,d⟩
  exact c.central m t a.row (g.terminal _ path)

theorem ordinary_attached (m : Reverse.Minimum G) (g : Stage G p D l)
    (path : ReflTransGen (Transit G p D) l k) (a : Histories.OrdinaryUse G D k I x)
    (unc : ¬ CountedFour G l.state.B (l.rows I)) :
    ∃ u, Histories.Attached G l.state.B (l.rows I) u := by
  obtain ⟨i,z,lab⟩ := a.label m (g.reached m path)
  obtain ⟨u,old⟩ := Histories.carry_label m (g.terminal _ path) ⟨z,lab⟩
  have record := (g.tied.stable m).left.label _ _ _ old
  by_contra no
  apply unc
  refine ⟨l.rows I,mem_counted.mpr ⟨record.sub,.node record.four
    ⟨_,record.four.insert record.record,subset_insert _ _⟩,?_⟩,Subset.refl _⟩
  intro v vr y yb e
  by_contra out
  exact no ⟨v,vr,card_pos.mpr ⟨y,mem_anchors.mpr ⟨mem_sdiff.mpr ⟨yb,out⟩,e⟩⟩⟩

theorem ordinary_support (m : Reverse.Minimum G) (g : Stage G p D l)
    (path : ReflTransGen (Transit G p D) l k) (a : Histories.OrdinaryUse G D k I x)
    (unc : ¬ CountedFour G l.state.B (l.rows I)) :
    support G (l.rows I) = (↑(insert x (k.rows I)) : Set V) ∧
      actualRows G p D l I = insert x (k.rows I) := by
  have t := g.reached m path
  have f := (a.site m t path).index m g
  obtain ⟨u,h⟩ := ordinary_attached m g path a unc
  have later := Histories.attached_stays m g path f h
  have only : Sole G (k.rows I) x := by
    rw [a.row] at later ⊢
    obtain ⟨J,W,crit,hx,dec,hi⟩ := a.high
    exact ⟨fun _ hv => (mem_anchors.mp hv).2,fun _ =>
      (crit.enlarge sdiff_subset).exit_unique (t.tied.stable m).primary.flip t.tied.filled.flip
        m hx hi later.1 later.2⟩
  have key := (g.support_eq m f path).symm.trans only.support_eq
  refine ⟨key,Subset.antisymm (fun _ hv => key.le (f.support m hv)) ?_⟩
  refine insert_subset ?_ (actualRows_in path _)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (k.rows I ∩ options G p k.state).card from
    lt_of_lt_of_le (by decide : 0 < 2) (a.many m t))
  obtain ⟨row,mem⟩ := mem_inter.mp hy
  rw [g.actualRows_eq path I]
  exact (a.option t row (mem_options.mp mem)).departure_row m a.row

end BK9.V3.Partition
