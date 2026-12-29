import SinkDegrees

/-! # The graph on the releases and a set of fixed vertices -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t u : Sides V} {b : Bool}
    {K : Holds V} {D C A B : Finset V} {p : V → V} {z : V}

noncomputable def releaseSetAt (G : SimpleGraph V) [DecidableRel G.Adj] (s : Sides V) (b : Bool) :=
  s b \ fixed G s b

omit [Fintype V] in
private theorem counted_image (inj : Set.InjOn p (↑A : Set V))
    (sub : ∀ i ∈ A, p i ∈ B)
    (edge : ∀ i ∈ A, ∀ j ∈ A, G.Adj i j → G.Adj (p i) (p j)) :
    crossing G A A ≤ crossing G B B ∧
      (crossing G A A = crossing G B B →
        ∀ i ∈ A, ∀ j ∈ A, G.Adj (p i) (p j) → G.Adj i j) := by
  let f (e : V × V) := (p e.1,p e.2)
  have inc : (cutEdges G A A).image f ⊆ cutEdges G B B := by
    intro e h
    obtain ⟨v,k,rfl⟩ := mem_image.mp h
    obtain ⟨i,j,a⟩ := mem_cutEdges.mp k
    exact mem_cutEdges.mpr ⟨sub _ i,sub _ j,edge _ i _ j a⟩
  have one : Set.InjOn f (↑(cutEdges G A A) : Set (V × V)) := by
    intro e he d hd eq
    obtain ⟨i,j,_⟩ := mem_cutEdges.mp he
    obtain ⟨k,l,_⟩ := mem_cutEdges.mp hd
    exact Prod.ext (inj i k (Prod.mk.inj eq).1) (inj j l (Prod.mk.inj eq).2)
  rw [← card_cutEdges,← card_cutEdges,← card_image_of_injOn one]
  refine ⟨card_le_card inc,?_⟩
  intro eq i hi j hj adj
  have h : (p i,p j) ∈ cutEdges G B B := mem_cutEdges.mpr ⟨sub i hi,sub j hj,adj⟩
  obtain ⟨d,hd,e⟩ := mem_image.mp ((eq_of_subset_of_card_le inc eq.ge).ge h)
  obtain ⟨u,v,g⟩ := mem_cutEdges.mp hd
  rwa [inj u hi (Prod.mk.inj e).1,inj v hj (Prod.mk.inj e).2] at g

omit [Fintype V] in
private theorem Projection.on_slice (a : Projection G s t b p) (df : D ⊆ fixed G s b)
    (seen : ∀ z ∈ D, Seen G (s b) z) :
    Set.InjOn p (↑(slice G t b D) : Set V) ∧
    (∀ i ∈ slice G t b D, p i ∈ slice G s b D) ∧
    (∀ i ∈ slice G t b D, ∀ j ∈ slice G t b D, G.Adj i j → G.Adj (p i) (p j)) := by
  classical
  have sub : slice G t b D ⊆ t b :=
    union_subset sdiff_subset ((df.trans a.same.ge).trans (filter_subset ..))
  have h {i} (k : i ∈ slice G t b D) (e : i ∈ fixed G t b) :=
    seen i ((mem_union.mp k).resolve_left (fun l => (mem_sdiff.mp l).2 e))
  refine ⟨a.inj.mono (by exact_mod_cast sub),?_,fun i hi j hj => a.edge _ (sub hi) (h hi) _ (sub hj) (h hj)⟩
  intro i k
  rcases mem_union.mp k with left|right
  · exact mem_union_left _ (mem_sdiff.mpr ⟨a.maps _ (sub k),
      fun e => (mem_sdiff.mp left).2 ((a.fixed_iff _ (sub k)).mp e)⟩)
  exact mem_union_right _ (by rwa [a.pins i (sub k) (mem_filter.mp (df right)).1])

omit [Fintype V] in
private theorem Projection.release_bounds (a : Projection G s t b p) :
    (releaseSetAt G t b).card ≤ (releaseSetAt G s b).card ∧
    crossing G (releaseSetAt G t b) (releaseSetAt G t b) ≤
      crossing G (releaseSetAt G s b) (releaseSetAt G s b) := by
  have h := a.on_slice (empty_subset _) (by simp)
  simp only [slice,union_empty] at h
  exact ⟨card_le_card_of_injOn p (fun _ i => h.2.1 _ i) h.1,(counted_image h.1 h.2.1 h.2.2).1⟩

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s)
    (path : ReflTransGen (P.Move G r K b) s t)
include m sel sink path

theorem release_totals :
    (releaseSetAt G t b).card = (releaseSetAt G s b).card ∧
    crossing G (releaseSetAt G t b) (releaseSetAt G t b) =
      crossing G (releaseSetAt G s b) (releaseSetAt G s b) := by
  obtain ⟨_,a⟩ := sink_projection m sel sink path
  obtain ⟨_,c⟩ := sink_projection m sel (sink_again sink path) (sink _ path)
  exact ⟨le_antisymm a.release_bounds.1 c.release_bounds.1,
    le_antisymm a.release_bounds.2 c.release_bounds.2⟩

omit m sel sink path [Fintype V] in
private theorem slice_count (df : D ⊆ fixed G s b) :
    crossing G (slice G s b D) (slice G s b D) =
      crossing G (releaseSetAt G s b) (releaseSetAt G s b) +
      2 * crossing G (releaseSetAt G s b) D + crossing G D D := by
  have dis : Disjoint (releaseSetAt G s b) D := disjoint_sdiff.symm.mono_right df
  have add (A B C : Finset V) (d : Disjoint B C) :
      crossing G A (B ∪ C) = crossing G A B + crossing G A C := sum_union d
  change crossing G (releaseSetAt G s b ∪ D) (releaseSetAt G s b ∪ D) = _
  rw [add _ _ _ dis,crossing_comm _ _ (releaseSetAt ..),add _ _ _ dis,
    crossing_comm _ (releaseSetAt G s b ∪ D),add _ _ _ dis,crossing_comm _ D (releaseSetAt ..)]
  omega

/-- If D occurs in witnesses here and is full there, the projection
identifies the entire graphs on D and the releases, fixing D pointwise. -/
theorem slice_iso (df : D ⊆ fixed G s b) (seen : ∀ z ∈ D, Seen G (s b) z)
    (clear : Disjoint D (P.holes G r K t b)) :
    ∃ p : V → V, Set.InjOn p (↑(slice G t b D) : Set V) ∧
      (slice G t b D).image p = slice G s b D ∧ (∀ i ∈ D, p i = i) ∧
      ∀ i ∈ slice G t b D, ∀ j ∈ slice G t b D, (G.Adj i j ↔ G.Adj (p i) (p j)) := by
  classical
  obtain ⟨p,a⟩ := sink_projection m sel sink path
  have dt := df.trans a.same.ge
  obtain ⟨inj,sub,edge⟩ := a.on_slice df seen
  obtain ⟨cards,num⟩ := release_totals m sel sink path
  have eq : crossing G (releaseSetAt G t b) D = crossing G (releaseSetAt G s b) D := by
    apply sum_congr rfl
    intro i h
    have le := a.top (df h) (seen _ h)
    have ge : degIn G (s b) i ≤ degIn G (t b) i :=
      le_of_not_gt fun lt => Finset.disjoint_left.mp clear h
        (mem_filter.mpr ⟨dt h,s,sink _ path,lt⟩)
    have split (l : Sides V) : degIn G (l b) i =
        degIn G (fixed G l b) i + degIn G (releaseSetAt G l b) i := by
      rw [releaseSetAt,← degIn_union disjoint_sdiff,union_sdiff_of_subset (show fixed G l b ⊆ l b from filter_subset ..)]
    have ht := split t
    rw [a.same] at ht
    have := split s
    omega
  have both := (counted_image inj sub edge).2 (by rw [slice_count dt,slice_count df,num,eq])
  refine ⟨p,inj,eq_of_subset_of_card_le (image_subset_iff.mpr sub) ?_,?_,
    fun i h j k => ⟨edge i h j k,both i h j k⟩⟩
  · rw [card_image_of_injOn inj]
    unfold slice
    rw [card_union_of_disjoint (disjoint_sdiff.symm.mono_right df),
      card_union_of_disjoint (disjoint_sdiff.symm.mono_right dt)]
    exact Nat.add_le_add_right cards.ge _
  · exact fun i h => a.pins _ (mem_filter.mp (dt h)).1 (mem_filter.mp (df h)).1

#print axioms slice_iso
end ThreeEdges.Support.Policy
