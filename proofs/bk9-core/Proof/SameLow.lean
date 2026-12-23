import MarkedRows

/-! # The low c completes X when it sees x,y, XV §5.2 -/

namespace BK9.V3.Slots.MarkedSide
open Finset SimpleGraph HighLabels BK9.V3.Partition Displays.WitnessPlacement
open scoped Classical
variable {A N V : Type*} [DecidableEq V] [Fintype V]
    {F : Restriction A N V} {G J I : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel J.Adj]
    {s t : A} {S U T W R : Finset V} {P Q : Finset (Finset V)}
    {p y x z a b c d g : V} {X Z D : N} {M : MovingFamily G F}
    (f : MarkedSide M s J S P U T p y x z a b c X Z)
    (az : a ∈ F.family.pool Z) (e : EndPlacement M) (xc : J.Adj x c)
include f az e xc

theorem complete_c : c ∈ (F.site X).carrier ∧ (F.site X).seven = true := by
  have cap := e.cap f.occurs f.shape.c_low f.shape.left.ne
    f.shape.left_ne.symm (f.shape.low_ne (by simp : a ∈ ({a,b,c} : Finset V)) f.shape.dy.1).symm
    (F.family.high_mem _ _ _ f.left) (F.family.high_mem _ _ _ f.mate) (f.aZ az)
    xc.symm f.shape.yc.symm f.shape.ac_adj.symm
  have ch := (M.positions f.occurs).inside (mem_filter.mp f.shape.c_low).1
  have cz : c ∉ (F.site Z).carrier := by
    intro mem
    have zc := ((M.positions f.occurs).touch f.shape.dz f.right.2 mem ch
      (f.shape.low_ne (by simp) f.shape.dz.1).symm).2
    have hit : z ∈ anchors J S c := mem_anchors.mpr ⟨f.shape.old.hy,zc.symm⟩
    rw [f.shape.c_contacts f.shape.dx.1 f.shape.left.ne xc,mem_insert,mem_insert,
      mem_insert,mem_singleton] at hit
    exact hit.elim f.shape.right.symm fun h => h.elim f.shape.right_ne.symm fun k =>
      k.elim f.shape.swap.right_ne.symm f.shape.old.ne.symm
  have cx := cap.elim id (fun h => h.resolve_right cz)
  exact ⟨cx,M.three_members f.left (in_carrier f.mate.2) cx
    ((M.positions f.occurs).inside f.shape.fresh.hy) ch f.shape.left.ne xc.ne f.shape.yc.ne⟩

theorem c_budget (test : LabelTests M) (ch : c ∈ F.H t) :
    (anchors G (F.H t) c).card ≤ 5 := by
  obtain ⟨cx,seven⟩ := f.complete_c az e xc
  have sub : anchors G (F.H t) c ∪ ((F.site X).carrier \ F.H t) ⊆ G.neighborFinset c := by
    intro i hi
    rw [G.mem_neighborFinset]
    rcases mem_union.mp hi with m | m
    · exact (mem_anchors.mp m).2
    exact M.nodes.seven X seven _ cx _ (mem_sdiff.mp m).1 (fun eq => (mem_sdiff.mp m).2 (eq ▸ ch))
  have dis : Disjoint (anchors G (F.H t) c) ((F.site X).carrier \ F.H t) :=
    Finset.disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 (mem_anchors.mp h).1
  have le := (card_le_card sub).trans ((G.card_neighborFinset_eq_degree c).le.trans (M.bound _))
  rw [card_union_of_disjoint dis] at le
  have := test.seven t X seven
  omega

theorem no_same [DecidableRel I.Adj] (test : LabelTests M) (re : Reentry M)
    (occ : M.occurs t I W Q) (pair : LowTriangle I W R a d) (cr : c ∈ R) : False := by
  have o := (M.inputs occ).witness
  have ch := o.sub (mem_filter.mp (pair.low cr)).1
  have out := f.c_fixed e.separate az
  have two : (F.family.occupied t X).card = 2 := by
    rw [F.family.size,← F.family.size s,f.x_pair (out X),card_pair f.shape.left.ne]
  obtain ⟨cx,seven⟩ := f.complete_c az e xc
  have links : F.family.occupied t X ⊆ anchors G (F.H t) c := by
    intro i hi
    have ix := F.family.within t X hi
    exact mem_anchors.mpr ⟨(mem_inter.mp hi).2,M.nodes.seven X seven _ cx _ (in_carrier ix)
      (fun eq => out X (eq.symm ▸ ix))⟩
  have new {i} (hi : i ∈ F.family.occupied t X) (id' : i ≠ d) :
      i ∉ anchors I W c := by
    intro mem
    have ix := F.family.within t X hi
    rw [pair.neighbors cr] at mem
    have hit := (mem_erase.mp mem).2
    rw [mem_insert,mem_insert] at hit
    exact hit.elim (fun eq => f.diff (Displays.pool_unique (eq ▸ ix) az))
      fun h => h.elim id' (fun ir => (M.pair_fixed occ pair s).2 _ ir X ix)
  have dx : d ∈ F.family.occupied t X := by
    by_contra no
    have dis : Disjoint (F.family.occupied t X) (anchors I W c) :=
      Finset.disjoint_left.mpr fun _ hi => new hi (fun eq => no (eq ▸ hi))
    have inc := (o.anchors_le c).trans (filter_subset_filter _ o.sub)
    have le := (card_le_card (union_subset links inc)).trans (f.c_budget az e xc test ch)
    rw [card_union_of_disjoint dis,two] at le
    have four : (anchors I W c).card = 4 := (mem_filter.mp (pair.low cr)).2
    omega
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < ((F.family.occupied t X).erase d).card by
    rw [card_erase_of_mem dx,two]; decide)
  obtain ⟨wd,wo⟩ := mem_erase.mp hw
  have wx := F.family.within t X wo
  have dp := F.family.within t X dx
  have extra : WitnessExtraContact G (F.H t) I W c w :=
    ⟨(mem_inter.mp wo).2,(mem_anchors.mp (links wo)).2,new wo wd,
    .inr ⟨d,mem_erase.mpr ⟨(pair.second _ cr).ne,pair.hy⟩,M.nodes.clique X wx dp wd⟩⟩
  obtain ⟨B,mn⟩ := M.primary t
  obtain ⟨gain,eq⟩ := o.spare mn (M.bound _) (mem_filter.mp (pair.low cr)).1 extra
  have at' : a ∈ F.family.occupied t Z := mem_inter.mpr ⟨az,o.sub pair.hx⟩
  apply re.initiation occ occ pair cr (pair.low cr) at' dp cx wo gain eq (pair.first _ cr).symm
  intro i hi
  rw [pair.neighbors cr]
  exact mem_erase.mpr ⟨(mem_erase.mp hi).1,mem_insert_of_mem (mem_insert_of_mem (mem_erase.mp hi).2)⟩

end BK9.V3.Slots.MarkedSide
