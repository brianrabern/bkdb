import HistoriesOrdinary

/-! VII §4, second test. Of the three central vertices, the initiating
high is already on H at the use and both of the other two can enter H.
The current T occupants therefore belong to the mobile pool. -/

namespace BK9.V3.Histories
open Finset Relation BK9.V3.Partition

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {p : Position V} {L K : Lift V}
  {x y z u v : V} {D I : Finset V}

structure TwoUse (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Finset V) (K : Lift V) (I : Finset V) (x y z : V) : Prop where
  row : K.rows I = anchors G K.state.B x
  high : High G (K.state.H \ D) x
  pair : ∃ i R w, K.state.right i = some (R,w) ∧ x ∈ R ∧
    Double G (anchors G K.state.B x) R y x z

namespace TwoUse
variable (a : TwoUse G D K I x y z)
  (m : Reverse.Minimum G) (t : BK9.V3.Partition.Stage G p D K)
include a t

theorem first : Initiate G p D K.state x y (K.state.turn x y) := by
  obtain ⟨J,W,w,hx,dec,hi⟩ := a.high
  obtain ⟨i,R,b,lab,xr,d⟩ := a.pair
  exact ⟨t.tied,t.declared,⟨J,W,w,hx,dec,.double hi lab xr d⟩,rfl⟩

include m

theorem second : Initiate G p D K.state x z (K.state.turn x z) := by
  obtain ⟨J,W,w,hx,dec,hi⟩ := a.high
  obtain ⟨i,R,b,lab,xr,d⟩ := a.pair
  have act : Protected G K.state.flip i x R :=
    ⟨t.tied.filled.flip,⟨J,W,w.enlarge sdiff_subset,hx,dec,hi⟩,⟨b,lab⟩,xr⟩
  have other : Double G (anchors G K.state.B x) R z x y :=
    ⟨(act.paired m (t.tied.stable m).flip.toGood d.sp).flip m,d.xp,d.diff.symm⟩
  exact ⟨t.tied,t.declared,⟨J,W,w,hx,dec,.double hi lab xr other⟩,rfl⟩

theorem mobile (path : ReflTransGen (Transit G p D) L K) (hu : u ∈ ({x,y,z} : Finset V)) :
    Mobile G p D L u := by
  simp only [mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl|rfl
  · exact ⟨K,path,(mem_sdiff.mp a.high.mem).1⟩
  · exact (Mobile.entrant (a.first t) m).before path
  · exact (Mobile.entrant (a.second m t) m).before path

end TwoUse

/-- The two T occupants and the visibility test refer to L, not K. -/
def TwoTest (G : SimpleGraph V) [DecidableRel G.Adj] (p : Position V) (D : Finset V)
    (L : Lift V) (I : Finset V) (v : V) : Prop :=
  ∃ K, ReflTransGen (Transit G p D) L K ∧ ∃ x y z, TwoUse G D K I x y z ∧
    (L.rows I ∩ {x,y,z}).card = 2 ∧ degIn G (L.rows I ∩ {x,y,z}) v = 1

theorem TwoTest.node (h : TwoTest G p D L I v) (m : Reverse.Minimum G)
    (g : BK9.V3.Partition.Stage G p D L) (f : FourIndex G L I) :
    Changing G p D L I ∧ Node G (Wide G p) L.state D v (L.rows I) (mobileRows G p D L I) := by
  obtain ⟨K,path,x,y,z,a,two,one⟩ := h
  have t := g.reached m path
  have use : Changing G p D L I := ⟨K,path,x,y,_,a.first t,a.row⟩
  have sub : L.rows I ∩ {x,y,z} ⊆ mobileRows G p D L I := by
    intro u hu
    obtain ⟨hit,mem⟩ := mem_inter.mp hu
    exact mem_mobileRows.mpr ⟨hit,a.mobile m t path mem⟩
  refine ⟨use,changing_node use m g f (two.symm.le.trans (card_le_card sub)) ?_ ?_⟩
  · have pos : 0 < degIn G (L.rows I ∩ {x,y,z}) v := by omega
    obtain ⟨u,hu⟩ := card_pos.mp pos
    exact ⟨u,sub (mem_anchors.mp hu).1,(mem_anchors.mp hu).2⟩
  intro full
  have le : (L.rows I ∩ {x,y,z}).card ≤ degIn G (L.rows I ∩ {x,y,z}) v :=
    card_le_card fun _ hu => mem_anchors.mpr ⟨hu,full _ (sub hu)⟩
  omega

end BK9.V3.Histories
