import Partition.OriginalOption

/-! # A353 v2 VI §3. No opposite five and a filled primary minimum in Y -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {i x : V} {p q : Position V} {Q R L : Finset V}

/-- Every supporting index has an original option. The first departure
therefore puts all omissions on the same index. At most two can lie there
because four occupants of that support are on the other side. -/
theorem Obstruction.few (o : Obstruction G p q L Q) (m : Reverse.Minimum G) :
    (omissions G L Q).card ≤ 2 := by
  rcases (omissions G L Q).eq_empty_or_nonempty with empty | ⟨t,ht⟩
  · simp [empty]
  obtain ⟨i,d⟩ := mem_assigned.mp ((o.options _ ht).data m o.chosen).1
  obtain ⟨x,mem,vx,old⟩ := o.original m ht d.2.1
  have xq := (mem_omissions.mp mem).1
  refine (card_le_card ?_).trans (o.at_most_two m i)
  intro u hu
  refine mem_inter.mpr ⟨(mem_omissions.mp hu).1,?_⟩
  obtain ⟨j,d'⟩ := mem_assigned.mp ((o.options _ hu).data m o.chosen).1
  by_cases same : i = j
  · exact same.symm ▸ d'.2.1
  obtain ⟨y,other,vy,orig⟩ := o.original m hu d'.2.1
  have yq := (mem_omissions.mp other).1
  have sep := o.chosen.first.terminal.actual_apart m o.chosen.first.toReady same
  have ne : x ≠ y := fun e => disjoint_left.mp sep vx (e.symm ▸ vy)
  exact (first_departure m o.chosen (o.options _ mem) (o.options _ other) same vx vy old orig
    (o.not_special m xq i) (o.not_special m yq j) (o.five.isClique xq yq ne)).elim

theorem Ordinary.free_other (a : Ordinary G q i x R) (m : Reverse.Minimum G)
    (c : Chosen G p q) : Free G (insert x q.H) := by
  intro Q sub five
  have g := c.stable m
  have dis : Disjoint Q q.B :=
    (disjoint_insert_left.mpr ⟨a.hole.1,g.primary.disj.symm⟩).mono_left sub
  have o : Obstruction G p q (insert x q.H) Q :=
    ⟨c,five,sub,dis,fun _ => a.omission_option m c.toBest sub five⟩
  have lo := (a.omissions_many m c.toBest sub five).2
  have hi := o.few m
  omega

theorem Chosen.less_holes (c : Chosen G p q) (m : Reverse.Minimum G)
    (hole : Hole q.B q.H x) :
    ∃ r, Restricted G p q r ∧ (holes r.B r.H).card < (holes q.B q.H).card := by
  have before := holes_eq (c.stable m).primary.disj
  rcases c.toBest.ordinary_side m hole with ⟨i,R,a⟩ | ⟨i,R,a⟩
  · obtain ⟨r,step,left,right⟩ := a.fill_other m c.toBest (a.free_other m c)
    have after := holes_eq (step.target.stable m).primary.disj
    rw [left,right,card_insert_of_notMem hole.2] at after
    exact ⟨r,step,by rw [left,right]; omega⟩
  obtain ⟨r,step,left,right⟩ := a.fill_other m c.flip.toBest (a.free_other m c.flip)
  have after := holes_eq (step.target.stable m).primary.disj
  change r.B = q.H at left
  change r.H = insert x q.B at right
  rw [left,right,card_insert_of_notMem hole.1] at after
  refine ⟨r.flip,by simpa using step.flip,?_⟩
  change (holes r.H r.B).card < _
  rw [holes_comm r.H r.B,left,right]
  omega

theorem Chosen.fill_all (c : Chosen G p q) (m : Reverse.Minimum G) :
    ∃ r, ReflTransGen (Restricted G p) q r ∧ Chosen G p r ∧ Filled r.B r.H := by
  classical
  let _ := Fintype.ofFinite (Position V)
  let orbit := univ.filter (ReflTransGen (Restricted G p) q)
  obtain ⟨r,hr,min⟩ := exists_min_image orbit (fun r => (holes r.B r.H).card)
    ⟨q,mem_filter.mpr ⟨mem_univ _,.refl⟩⟩
  have up := (mem_filter.mp hr).2
  have g := c.reached up
  refine ⟨r,up,g,?_⟩
  intro x
  by_contra! bad
  obtain ⟨s,step,lt⟩ := g.less_holes m (x := x) bad
  exact (not_le_of_gt lt) (min s (mem_filter.mpr ⟨mem_univ _,up.tail step⟩))

theorem filled_exists (m : Reverse.Minimum G) :
    ∃ p q, Chosen G p q ∧ Filled q.B q.H := by
  obtain ⟨p,q,c⟩ := chosen_exists m
  obtain ⟨r,_,g,fill⟩ := c.fill_all m
  exact ⟨p,r,g,fill⟩

end BK9.V3.Partition
