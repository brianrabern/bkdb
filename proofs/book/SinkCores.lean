import SinkMass

/-! # A static family of minimal obstructions on the fixed vertices -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t u : Sides V} {b : Bool}
    {K : Holds V} {D C A B : Finset V} {p : V → V} {z : V}

/-- D is a minimal set of fixed vertices which, together with the
releases, needs a fifth colour at the indicated position. -/
structure CoreAt (G : SimpleGraph V) [DecidableRel G.Adj] (s : Sides V)
    (b : Bool) (D : Finset V) : Prop where
  sub : D ⊆ fixed G s b
  bad : ¬ ColOn G (slice G s b D) 4
  proper : ∀ C ⊂ D, ColOn G (slice G s b C) 4

/-- The family is specified once for the entire sink. -/
def InCatalogue (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) (s : Sides V) (b : Bool) (D : Finset V) : Prop :=
  ∃ t, ReflTransGen (P.Move G r K b) s t ∧ CoreAt G t b D

/-- Test all trials here, including those that are not moves. -/
def Exposed (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) (t : Sides V) (b : Bool) (z : V) : Prop :=
  ∃ x w, P.Trial G r K t b x w ∧ G.Adj w z ∧ ¬ G.Adj x z

omit [Fintype V] in
theorem core_inside (sub : D ⊆ fixed G s b) (bad : ¬ ColOn G (slice G s b D) 4) :
    ∃ C ⊆ D, CoreAt G s b C := by
  classical
  let L := D.powerset.filter fun C => ¬ ColOn G (slice G s b C) 4
  have hd : D ∈ L := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,bad⟩
  obtain ⟨C,h,small⟩ := exists_min_image L card ⟨D,hd⟩
  have cd := mem_powerset.mp (mem_filter.mp h).1
  refine ⟨C,cd,cd.trans sub,(mem_filter.mp h).2,?_⟩
  intro A k
  by_contra no
  exact (card_lt_card k).not_ge (small _ (mem_filter.mpr ⟨mem_powerset.mpr (k.1.trans cd),no⟩))

theorem CoreAt.seen (a : CoreAt G s b D) (hz : z ∈ D) : Seen G (s b) z := by
  classical
  obtain ⟨T,sub,J,le,j,_⟩ := exists_criticalOn a.bad
  have side : slice G s b D ⊆ s b :=
    union_subset sdiff_subset (a.sub.trans (filter_subset ..))
  refine ⟨J,T,⟨sub.trans side,le,j⟩,?_⟩
  by_contra out
  apply j.bad
  apply colOn_of_subgraph (a.proper _ (erase_ssubset hz)) _ (fun _ _ _ _ e => le e)
  intro i hi
  exact (mem_union.mp (sub hi)).elim (mem_union_left _) fun h =>
    mem_union_right _ (mem_erase.mpr ⟨fun eq => out (eq ▸ hi),h⟩)

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s)
    (path : ReflTransGen (P.Move G r K b) s t)
include m sel sink path

/-- Any deficit can be detected by a single trial at this position.
That particular trial need not be authorised by a high. -/
theorem gain_of_drop (_zf : z ∈ fixed G s b)
    (drop : degIn G (s b) z < degIn G (t b) z) : P.Exposed G r K s b z := by
  classical
  obtain ⟨p,inj,h⟩ := match_positions sel m sink path
  by_contra no
  apply drop.not_ge
  apply card_le_card_of_injOn p _ (inj.mono (by exact_mod_cast filter_subset ..))
  intro v k
  obtain ⟨vt,e⟩ := mem_anchors.mp k
  rcases h v vt with ⟨eq,vs⟩|⟨out,ps,_,L,a⟩
  · rw [Finset.mem_coe,eq]
    exact mem_anchors.mpr ⟨vs,e⟩
  have tr := a.trial m sel (by simp : p v ∈ {v,p v}) ps (mem_insert_self ..)
    (((a.cur.1.1.1 b).2 v).resolve_left out)
  exact mem_anchors.mpr ⟨ps,by_contra fun miss =>
    no ⟨p v,v,tr,e.symm,fun k => miss k.symm⟩⟩

omit sink path in
theorem CoreAt.unexposed (a : CoreAt G s b D) (hz : z ∈ D) :
    ¬ P.Exposed G r K s b z := by
  classical
  rintro ⟨x,w,tr,adj,no⟩
  obtain ⟨J,W,j,zw⟩ := a.seen hz
  have ne : z ≠ x := fun eq => (mem_filter.mp (a.sub hz)).2 (eq.symm ▸ tr.rel)
  exact no (tr.sees m sel j zw ne adj)

omit path in
theorem CoreAt.clear (a : CoreAt G s b D) : Disjoint D (P.holes G r K s b) := by
  classical
  apply Finset.disjoint_left.mpr
  intro i di h
  obtain ⟨_,u,l,more⟩ := mem_filter.mp h
  exact (seen_top m sel sink l (a.sub di) (a.seen di)).not_gt more

/-- No smaller fixed part can be bad even at a different position. -/
theorem CoreAt.paint (a : CoreAt G s b D) (small : C ⊂ D) :
    ColOn G (slice G t b C) 4 := by
  classical
  obtain ⟨p,q⟩ := sink_projection m sel sink path
  obtain ⟨c,bound,proper⟩ := a.proper C small
  have dt := ((small.1.trans a.sub).trans q.same.ge)
  have sub : slice G t b C ⊆ t b := union_subset sdiff_subset (dt.trans (filter_subset ..))
  have maps {v} (h : v ∈ slice G t b C) : p v ∈ slice G s b C := by
    rcases mem_union.mp h with k|k
    · exact mem_union_left _ (mem_sdiff.mpr ⟨q.maps _ (sub h),
        fun f => (mem_sdiff.mp k).2 ((q.fixed_iff _ (sub h)).mp f)⟩)
    exact mem_union_right _ (by rwa [q.pins v (sub h)
      (mem_filter.mp (a.sub (small.1 k))).1])
  have see {v} (h : v ∈ slice G t b C) (f : v ∈ fixed G t b) :=
    a.seen (small.1 ((mem_union.mp h).resolve_left fun k => (mem_sdiff.mp k).2 f))
  exact ⟨c ∘ p,fun _ h => bound _ (maps h),fun _ h _ k e =>
    proper _ (maps h) _ (maps k) (q.edge _ (sub h) (see h) _ (sub k) (see k) e)⟩

theorem CoreAt.returns (a : CoreAt G s b D) (clear : Disjoint D (P.holes G r K t b)) :
    CoreAt G t b D := by
  classical
  obtain ⟨p,_,onto,_,iso⟩ := slice_iso m sel sink path a.sub (fun _ => a.seen) clear
  refine ⟨a.sub.trans (fixed_eq m sel sink path).ge,?_,fun _ => a.paint m sel sink path⟩
  rintro ⟨c,bound,proper⟩
  apply a.bad
  have inv (v : V) : ∃ i, v ∈ slice G s b D → i ∈ slice G t b D ∧ p i = v := by
    by_cases k : v ∈ slice G s b D
    · obtain ⟨i,h,e⟩ := mem_image.mp (onto.ge k)
      exact ⟨i,fun _ => ⟨h,e⟩⟩
    exact ⟨v,fun h => (k h).elim⟩
  choose g hg using inv
  refine ⟨c ∘ g,fun _ h => bound _ (hg _ h).1,?_⟩
  intro i hi j hj e
  apply proper _ (hg _ hi).1 _ (hg _ hj).1
  apply (iso _ (hg _ hi).1 _ (hg _ hj).1).mpr
  rwa [(hg _ hi).2,(hg _ hj).2]

/-- The fixed obstruction occurs exactly at the positions missing
none of its contacts. -/
theorem catalogue_iff (old : P.InCatalogue G r K s b D) :
    CoreAt G t b D ↔ Disjoint D (P.holes G r K t b) := by
  obtain ⟨u,walk,a⟩ := old
  exact ⟨fun c => c.clear m sel (sink_again sink path),fun d =>
    a.returns m sel (sink_again sink walk) ((sink _ walk).trans path) d⟩

/-- An equivalent test comparing just pairs at t. -/
theorem trial_iff_core (old : P.InCatalogue G r K s b D) :
    CoreAt G t b D ↔ ∀ z ∈ D, ¬ P.Exposed G r K t b z := by
  classical
  refine ⟨fun a _ h => a.unexposed m sel h,?_⟩
  intro none
  apply (catalogue_iff m sel sink path old).mpr
  apply Finset.disjoint_left.mpr
  intro z hz h
  obtain ⟨zf,u,k,lt⟩ := mem_filter.mp h
  exact none _ hz (gain_of_drop m sel (sink_again sink path) k zf lt)

#print axioms catalogue_iff
#print axioms trial_iff_core
end ThreeEdges.Support.Policy
