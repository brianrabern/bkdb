import FourMate

/-! # Return to a protected label when its low neighbour becomes high -/

namespace BK9.V3.Slots.MarkedSide
open Finset SimpleGraph HighLabels BK9.V3.Partition
open scoped Classical
variable {A N V : Type*} [DecidableEq V] [Fintype V]
    {F : Restriction A N V} {G J I : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj] [DecidableRel I.Adj]
    {s t : A} {S U T W : Finset V} {P Q : Finset (Finset V)}
    {p y x z a b c d g : V} {X Z : N} {M : MovingFamily G F}
    (f : MarkedSide M s J S P U T p y x z a b c X Z)
    (az : a ∈ F.family.pool Z) (test : LabelTests M)
    (occ : M.occurs t I W Q) (ha : HighAt I W a)
include f az test occ ha

theorem returns (ps : p ∈ W) (u : V) (ut : u ∈ T) (us : u ∈ W) :
    u ∈ lowPart I 4 W ∧ ∀ v ∈ insert p T, u ≠ v → I.Adj u v := by
  have w := (M.inputs f.occurs).witness
  have o := (M.inputs occ).witness
  obtain ⟨B,h⟩ := M.primary t
  have no := test.spare f.occurs f.shape.label f.shape.fresh f.phigh (f.aZ az)
    (w.edges f.shape.pa) t (o.sub ha.1) u ut
  constructor
  · have le := o.critical.min_degree us
    apply mem_filter.mpr
    refine ⟨us,?_⟩
    by_contra ne
    exact no (o.saturated h (M.bound _) us (by omega)).1
  intro v vt ne
  have cl := ((M.inputs f.occurs).labels.fours _ f.shape.label).2.2
  have vh : v ∈ F.H t := (F.fixed_H (fun _ => (M.positions f.occurs).fixed f.shape.label vt)
    s t).mp (w.sub (((M.inputs f.occurs).labels.fours _ f.shape.label).1 vt))
  by_contra missing
  have extra : WitnessExtraContact G (F.H t) I W u v := by
    refine ⟨vh,w.edges (cl _ (mem_insert_of_mem ut) _ vt ne),
      fun hit => missing (mem_anchors.mp hit).2,?_⟩
    rcases mem_insert.mp vt with rfl | vm
    · exact .inl ps
    · exact .inr ⟨p,mem_erase.mpr ⟨(f.shape.fresh.first _ ut).ne,ps⟩,
        w.edges (f.shape.fresh.first _ vm).symm⟩
  exact no (o.spare h (M.bound _) us extra).1

theorem label_back (ps : p ∈ W) :
    T ⊆ lowPart I 4 W ∧ CliqueOn I (insert p T) := by
  have w := (M.inputs f.occurs).witness
  have o := (M.inputs occ).witness
  have sub : anchors I W p ⊆ insert a (insert b T) := by
    rw [← f.shape.q,M.high_contacts f.occurs f.phigh]
    exact ((o.anchors_le _).trans (filter_subset_filter _ o.sub)).trans
      (test.unchanged f.occurs f.shape.label f.shape.fresh f.phigh (f.aZ az) (w.edges f.shape.pa) t (o.sub ha.1))
  obtain ⟨u,hu,out⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b} : Finset V).card < (anchors I W p).card by
      rw [card_pair f.shape.ab]; exact lt_of_lt_of_le (by decide : 2 < 4) (o.critical.min_degree ps))
  have ut : u ∈ T := by
    have hit := sub hu
    simp only [mem_insert,mem_singleton] at hit out
    tauto
  have us := (mem_anchors.mp hu).1
  have present : T ⊆ W := by
    intro v vt
    by_cases ne : u = v
    · exact ne ▸ us
    have edge := (f.returns az test occ ha ps u ut us).2 _ (mem_insert_of_mem vt) ne
    by_contra absent
    -- An ambient edge of I need not imply membership in its support.
    have mark := (M.inputs f.occurs).labels.fours _ f.shape.label
    have vh := (F.fixed_H (fun _ => (M.positions f.occurs).fixed f.shape.label
      (mem_insert_of_mem vt)) s t).mp (w.sub (mark.1 (mem_insert_of_mem vt)))
    have extra : WitnessExtraContact G (F.H t) I W u v :=
      ⟨vh,o.edges edge,fun m => absent (mem_anchors.mp m).1,.inr ⟨p,
        mem_erase.mpr ⟨(f.shape.fresh.first _ ut).ne,ps⟩,
        w.edges (f.shape.fresh.first _ vt).symm⟩⟩
    obtain ⟨B,h⟩ := M.primary t
    exact test.spare f.occurs f.shape.label f.shape.fresh f.phigh (f.aZ az) (w.edges f.shape.pa) t (o.sub ha.1)
      u ut (o.spare h (M.bound _) us extra).1
  have all {v} (hv : v ∈ T) := f.returns az test occ ha ps v hv (present hv)
  refine ⟨fun _ hv => (all hv).1,?_⟩
  intro i hi j hj ij
  rcases mem_insert.mp hi with rfl | im
  · have jt := (mem_insert.mp hj).resolve_left ij.symm
    exact ((all jt).2 _ (mem_insert_self ..) ij.symm).symm
  exact (all im).2 _ hj ij

theorem still_high : HighAt I W p := by
  have w := (M.inputs f.occurs).witness
  have o := (M.inputs occ).witness
  have pa := w.edges f.shape.pa
  have mem : p ∈ anchors I W a := by
    rw [M.high_contacts occ ha]
    exact mem_anchors.mpr ⟨f.p_fixed t,pa.symm⟩
  obtain ⟨ps,ap⟩ := mem_anchors.mp mem
  obtain ⟨low,cl⟩ := f.label_back az test occ ha ps
  obtain ⟨B,h⟩ := M.primary t
  have cap := o.critical_cap h M.bound
  have data := M.inputs occ
  have split := data.labels.low_split o.critical data.ore cap
  refine ⟨ps,?_⟩
  by_contra no
  have le := cap _ ps
  have lo := o.critical.min_degree ps
  have p4 : p ∈ lowPart I 4 W := mem_filter.mpr ⟨ps,by omega⟩
  obtain ⟨v,hv,ne,av⟩ := split.four_mate _ (insert_subset p4 low)
    (by rw [card_insert_of_notMem f.shape.fresh.x_out,f.shape.fresh.size]) cl a ha p
    (mem_insert_self ..) ap
  exact test.misses f.occurs f.shape.label f.shape.fresh f.phigh (f.aZ az) pa v
    ((mem_insert.mp hv).resolve_left ne) (o.edges av)

end BK9.V3.Slots.MarkedSide
