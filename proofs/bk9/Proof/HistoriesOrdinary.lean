import HistoriesIndexed

/-! VII §4, first test. A use at a nonlarge, off-label high supplies
two mobile places. Every option seen now is mobile, even when its own
exchange occurs strictly before the chosen use of the index. -/

namespace BK9.V3.Histories
open Finset Relation BK9.V3.Partition

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {p q r : Position V} {L K : Lift V}
  {x y u v d i : V} {D I : Finset V}

structure OrdinaryUse (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Finset V) (K : Lift V) (I : Finset V) (x : V) : Prop where
  row : K.rows I = anchors G K.state.B x
  high : High G (K.state.H \ D) x
  small : ¬ Large G x
  off : Off K.state.right x

namespace OrdinaryUse
variable (a : OrdinaryUse G D K I x) (m : Reverse.Minimum G)
  (t : BK9.V3.Partition.Stage G p D K)
include a

omit [Fintype V] in
theorem high_full : High G K.state.H x := by
  obtain ⟨J,W,w,hx,dec,hi⟩ := a.high
  exact ⟨J,W,w.enlarge sdiff_subset,hx,dec,hi⟩

include m t

theorem depart : Departure G K.state x :=
  ⟨a.high_full.mem,a.small,a.off,a.high_full.saves m (t.tied.stable m).primary.flip⟩

theorem label : ∃ i w, K.state.left i = some (K.rows I,w) := by
  obtain ⟨i,active⟩ := (a.depart m t).activation m t.tied.toBest
  rw [a.row]
  exact ⟨i,active.label⟩

omit m in
theorem option (hit : u ∈ K.rows I) (o : OptionAt G p K.state u) :
    Initiate G p D K.state x u (K.state.turn x u) := by
  obtain ⟨J,W,w,hx,dec,hi⟩ := a.high
  exact ⟨t.tied,t.declared,⟨J,W,w,hx,dec,.high hi a.off (.inr o) (a.row ▸ hit)⟩,rfl⟩

theorem many : 2 ≤ (K.rows I ∩ options G p K.state).card := by
  rw [a.row]
  exact (a.depart m t).high_two m t.tied a.high_full

theorem site (path : ReflTransGen (Transit G p D) L K) : Changing G p D L I := by
  obtain ⟨y,h⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (a.many m t))
  obtain ⟨row,mem⟩ := mem_inter.mp h
  exact ⟨K,path,x,y,_,a.option t row (mem_options.mp mem),a.row⟩

theorem pair (path : ReflTransGen (Transit G p D) L K) :
    2 ≤ (mobileRows G p D L I).card := by
  apply (a.many m t).trans
  apply le_trans _ (mobile_mono m path I)
  apply card_le_card
  intro u hu
  obtain ⟨row,mem⟩ := mem_inter.mp hu
  exact mem_mobileRows.mpr ⟨row,Mobile.entrant (a.option t row (mem_options.mp mem)) m⟩

theorem mobile (path : ReflTransGen (Transit G p D) L K)
    (g : BK9.V3.Partition.Stage G p D L) (row : u ∈ L.rows I)
    (o : OptionAt G p L.state u) : Mobile G p D L u := by
  by_contra no
  have atK := o.reached g.tied.toChosen (transit_restricted m path)
  have act := a.option t (remains m path no row) atK
  exact no ((Mobile.entrant act m).before path)

/-- At the use, the other four contacts of an attached row are registered.
A declaration is off labels and cannot be the initiating high. -/
theorem clean (h : Attached G K.state.B (K.rows I) u) : ∀ d ∈ D, ¬ G.Adj u d := by
  rw [a.row] at h
  obtain ⟨i,z,lab⟩ := (t.tied.stable m).flip.exit_label m t.tied.filled.flip
    a.high_full a.small a.off h.1 h.2
  intro d hd edge
  have dx : d ≠ x := fun eq => (mem_sdiff.mp a.high.mem).2 (eq ▸ hd)
  exact t.declared.off d hd i _ z lab (mem_anchors.mpr
    ⟨mem_erase.mpr ⟨dx,t.declared.sub hd⟩,edge⟩)

end OrdinaryUse

/-- The first declaration test at the current four, using one extension
inside the same fixed-D component. -/
structure OrdinaryTest (G : SimpleGraph V) [DecidableRel G.Adj] (p : Position V)
    (D : Finset V) (L : Lift V) (I : Finset V) (v : V) : Prop where
  use : ∃ K, ReflTransGen (Transit G p D) L K ∧ ∃ x, OrdinaryUse G D K I x
  hit : ∃ u ∈ L.rows I, OptionAt G p L.state u ∧ G.Adj v u
  miss : ∀ u, Attached G L.state.B (L.rows I) u → ¬ G.Adj v u

theorem OrdinaryTest.node (h : OrdinaryTest G p D L I v) (m : Reverse.Minimum G)
    (g : BK9.V3.Partition.Stage G p D L) (f : FourIndex G L I)
    (unc : ¬ CountedFour G L.state.B (L.rows I)) :
    Changing G p D L I ∧ Node G (Wide G p) L.state D v (L.rows I) (mobileRows G p D L I) := by
  obtain ⟨K,path,x,a⟩ := h.use
  have t := g.reached m path
  have use := a.site m t path
  obtain ⟨u,hu,opt,edge⟩ := h.hit
  have mob := a.mobile m t path g hu opt
  refine ⟨use,changing_node use m g f (a.pair m t path)
    ⟨u,mem_mobileRows.mpr ⟨hu,mob⟩,edge⟩ (fun _ => ?_)⟩
  obtain ⟨i,z,lab⟩ := a.label m t
  refine ⟨⟨i,carry_label m (g.terminal _ path) ⟨z,lab⟩⟩,fun C hc sub => unc ⟨C,hc,sub⟩,?_⟩
  exact fun y hy => ⟨h.miss y hy,a.clean m t (attached_stays m g path f hy)⟩

end BK9.V3.Histories
