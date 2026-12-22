import ThreeTipsGroups

/-! A353 v2 VIII §5. Nonlarge groups and protected highs. -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W R : Finset V}
  {x y z u v a b i : V} {p q : Position V}

theorem High.nonlarge_group (hi : High G q.H x) (m : Reverse.Minimum G)
    (t : Tied G p q) (small : ¬ Large G x) :
    (highGroup G q.B x).card ≤ 3 ∧ Indep G ((highGroup G q.B x).erase x) := by
  have h := (t.stable m).primary.flip
  have ind : Indep G ((highGroup G q.B x).erase x) := fun _ ha _ hb =>
    pair_nonedge (hi.four m h) (mem_completions.mp (mem_highGroup G q.B x)) small
      (hi.group_tip m t ha) (hi.group_tip m t hb)
  refine ⟨?_,ind⟩
  by_contra! big
  obtain ⟨Y,sub,size⟩ := exists_subset_card_eq
    (show 3 ≤ ((highGroup G q.B x).erase x).card by
      rw [card_erase_of_mem (mem_highGroup ..)];omega)
  apply hi.no_three_tips h t.filled.flip m Y
  exact ⟨(hi.four m h).insert (mem_completions.mp (mem_highGroup ..)),size,
    fun _ i _ j => ind _ (sub i) _ (sub j),fun _ i => hi.group_tip m t (sub i)⟩

theorem Witness.two_high_group (w : Witness G q.H J W) (m : Reverse.Minimum G)
    (t : Tied G p q) (hx : x ∈ W) (high : 5 ≤ degIn J W x) (small : ¬ Large G x)
    (mem : y ∈ highGroup G q.B x) (diff : y ≠ x) (hy : 5 ≤ degIn J W y) :
    highGroup G q.B x = {x,y} := by
  have hi : High G q.H x := ⟨J,W,w,hx,_,high⟩
  have yw := (w.completion_group m t hx high).1 mem
  have hi' : High G q.H y := ⟨J,W,w,yw,_,hy⟩
  have eq := w.group_overlap m t hx high hi' mem (mem_highGroup ..)
  have star := (w.completion_group m t yw hy).2.2
  rw [highGroup,← eq] at star
  apply Subset.antisymm _ (insert_subset (mem_highGroup ..) (singleton_subset_iff.mpr mem))
  intro z hz
  by_contra out
  simp only [mem_insert,mem_singleton,not_or] at out
  exact (hi.nonlarge_group m t small).2 _ (mem_erase.mpr ⟨diff,mem⟩)
    _ (mem_erase.mpr ⟨out.1,hz⟩) (w.edges (star _ hz (Ne.symm out.2)))

/-- The precise local data needed when a nonlarge three occurs. -/
theorem Witness.nonlarge_three (w : Witness G q.H J W) (m : Reverse.Minimum G)
    (t : Tied G p q) (hx : x ∈ W) (high : 5 ≤ degIn J W x) (small : ¬ Large G x)
    (size : (highGroup G q.B x).card = 3) :
    Off q.right x ∧ ∃ y ∈ highGroup G q.B x, y ∈ lowPart J 4 W ∧ ¬ Off q.right y ∧
      degIn G q.H y = 4 ∧ degIn G (q.B \ anchors G q.B x) y = 1 ∧
      ∀ C ∈ counted G q.B, ∀ u ∈ C, G.Adj y u → u ∈ anchors G q.B x := by
  have hi : High G q.H x := ⟨J,W,w,hx,_,high⟩
  obtain ⟨a,ha,b,hb,diff⟩ := one_lt_card.mp
    (show 1 < ((highGroup G q.B x).erase x).card by
      rw [card_erase_of_mem (mem_highGroup ..),size];decide)
  have g := t.stable m
  obtain ⟨tips,la,lb,_,_,res⟩ := w.independent_pair g.primary.flip t.filled.flip m hx high
    small (hi.group_tip m t ha) (hi.group_tip m t hb) diff
  obtain ⟨off,left | right⟩ := g.pair_label m t.filled.flip hi small tips
  · exact ⟨off,a,(mem_erase.mp ha).2,la,left,res.left,res.exitA,
      fun _ hc _ hu e => by_contra fun n => (res.uncounted _ hc _ hu n).1 e⟩
  exact ⟨off,b,(mem_erase.mp hb).2,lb,right,res.right,res.exitB,
    fun _ hc _ hu e => by_contra fun n => (res.uncounted _ hc _ hu n).2 e⟩

/-- A label mate cannot have deletion decrease five. The recorded
completion would identify its opposite four and permit transfer. -/
theorem Protected.mate_no_save (c : Protected G q.flip i x R)
    (m : Reverse.Minimum G) (g : Stable G q) (yr : y ∈ R) (ne : y ≠ x) :
    cost G q.H ≠ cost G (q.H.erase y) + 5 := by
  intro save
  obtain ⟨z,lab⟩ := c.labelled
  have r := g.right.label _ _ _ lab
  have pair := c.paired m g.flip.toGood r.record
  have eq : anchors G q.B x = anchors G q.B y :=
    g.primary.flip.opp_coincide m.degree_le (r.sub yr) save
      (filter_subset ..) pair.right pair.wp (r.record _ yr).symm
  have hit : Completes G (anchors G q.B x) y := by
    rw [eq]
    exact fun _ hv => (mem_anchors.mp hv).2
  exact g.flip.no_transfer m c (show Double G R (anchors G q.B x) x z y from
    ⟨pair,hit,ne⟩) yr

theorem Witness.protected_mates (w : Witness G q.H J W) (m : Reverse.Minimum G)
    (t : Tied G p q) (hx : x ∈ W) (high : 5 ≤ degIn J W x)
    (lab : q.right i = some (R,z)) (xr : x ∈ R) :
    R ⊆ W ∧ R.erase x ⊆ lowPart J 4 W ∧ CliqueOn J R := by
  have g := t.stable m
  have c : Protected G q.flip i x R := ⟨t.filled.flip,⟨J,W,w,hx,_,high⟩,⟨z,lab⟩,xr⟩
  have r := g.right.label _ _ _ lab
  have sub := w.high_contacts g.primary.flip (m.degree_le _) hx high r.sub r.four xr
  have save (y) (hy : y ∈ R) (e : cost G q.H = cost G (q.H.erase y) + 5) : y = x :=
    by_contra fun ne => c.mate_no_save m g hy ne e
  refine ⟨sub,?_,?_⟩
  · intro y hy
    obtain ⟨ne,yr⟩ := mem_erase.mp hy
    have yw := sub yr
    refine mem_filter.mpr ⟨yw,le_antisymm ?_ (w.critical.min_degree yw)⟩
    by_contra! big
    exact ne (save _ yr (w.saturated g.primary.flip (m.degree_le _) yw big).1)
  intro u hu v hv diff
  by_contra miss
  have adj := r.four.isClique hu hv diff
  have left := (w.omitted g.primary.flip (m.degree_le _) (sub hu) (sub hv) adj miss).2.2.1
  have right := (w.omitted g.primary.flip (m.degree_le _) (sub hv) (sub hu) adj.symm
    (fun k => miss k.symm)).2.2.1
  exact diff ((save u hu left).trans (save v hv right).symm)

theorem Protected.group_cases (c : Protected G q.flip i x R)
    (m : Reverse.Minimum G) (g : Stable G q) (yr : y ∈ R) :
    (highGroup G q.B x).card = 1 ∨
    ((highGroup G q.B x).card = 2 ∧ anchors G q.B x ∈ counted G q.B ∧
     ∃ w ∈ anchors G q.B x, G.Adj y w) := by
  have xg := mem_highGroup G q.B x
  by_cases single : ∀ v ∈ highGroup G q.B x, v = x
  · exact .inl (card_eq_one.mpr ⟨x,Subset.antisymm (fun v hv => mem_singleton.mpr (single v hv))
      (singleton_subset_iff.mpr xg)⟩)
  push Not at single
  obtain ⟨v,hv,diff⟩ := single
  obtain ⟨z,lab⟩ := c.labelled
  have r := g.right.label _ _ _ lab
  have pair := c.paired m g.flip.toGood r.record
  have d : Double G R (anchors G q.B x) x z v := ⟨pair,mem_completions.mp hv,diff⟩
  have eq : highGroup G q.B x = {v,x} := by
    refine Subset.antisymm ?_ (insert_subset hv (singleton_subset_iff.mpr xg))
    intro u hu
    simpa only [mem_insert,mem_singleton,or_comm] using d.exact_right m (mem_completions.mp hu)
  obtain ⟨J,W,w,hx,dJ,hi⟩ := c.high
  exact .inr ⟨by rw [eq,card_pair diff],w.isolated g.primary.flip c.fill m hx hi d.sp diff,
    z,pair.wp,(r.record _ yr).symm⟩

end BK9.V3.Partition
