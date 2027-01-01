import SinkReadout

/-! # A new hole must be accompanied by a wholly exterior witness -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t u : Sides V} {b : Bool} {K : Holds V}
    {D A B Q R Z W F : Finset V} {v w x y z i : V} {c : V → ℕ}

variable {a : ℕ} (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s) (cur : (P.chosen G r).current K s)
    (df : D ⊆ fixed G s b) (stop : Stuck G s b D) (p : PairRow G s b D Q i c a)
    (path : ReflTransGen (P.Move G r K b) s t)

include m sel sink cur df stop p path in
/-- Keep the four occupants, allowing arbitrary changes in all other rows. -/
theorem PairRow.frame (low : ∀ v ∈ D, degIn G (slice G s b D) v ≤ 4)
    (now : Stuck G t b D) (cap : ∀ v ∈ D, degIn G (slice G t b D) v ≤ 4)
    (keep : Q ⊆ t b) : RowFrame G D Q (slice G t b D) := by
  have same := fixed_eq m sel sink path
  have dt := df.trans same.ge
  have next := (lift_path cur path).choose
  have row : Row G (t b) Q i := by
    intro v k
    refine ⟨?_,(p.row v k).2⟩
    by_contra n
    exact (mem_sdiff.mp (p.row.in_releases k)).2 (same.le (mem_filter.mpr ⟨keep k,n⟩))
  exact ⟨fun _ k => mem_sdiff.mpr ⟨mem_union_right _ k,fun j =>
      (mem_sdiff.mp (row.in_releases j)).2 (dt k)⟩,
    row.in_releases.trans subset_union_left,p.four,cap,p.pairs,
    fun _ l => row.exterior m sel next p.here p.four dt l,
    fun _ l _ h n => row.separate_four m sel next dt p.here p.four l h n,
    (p.separated m sel cur df stop low).2,
    fun _ paint _ k _ l => now.palette m sel next row p.here p.four dt p.pairs paint k l⟩

include m sel sink cur p path in
theorem PairRow.test (h : P.Trim G r K s b F) (sub : D ⊆ F)
    (stuck : Stuck G s b D) (now : Stuck G t b D) (keep : Q ⊆ t b) :
    let Y := slice G t b D
    let E := (Y \ Q) \ attached G D Q
    RowFrame G D Q Y ∧
      ((∃ J W, Witness G (t b) J W ∧ W ⊆ E) ∨
        (Disjoint (attached G D Q) (P.holes G r K t b) ∧
          (∀ v ∈ attached G D Q, degIn G Y v = 4) ∧
          ∀ e, FourOn G E e → ∃ d, FourOn G (Y \ Q) d ∧ ∀ v ∈ E, d v = e v)) := by
  intro Y E
  have dt := sub.trans h.sub
  have ht := h.along (fixed_eq m sel sink path) (sink _ path)
  have old (v) (k : v ∈ D) : degIn G (slice G s b D) v ≤ 4 :=
    (degIn_mono (union_subset_union Subset.rfl sub) v).trans
      ((Nat.le_add_right ..).trans (h.degree m sel sink cur (sub k)).le)
  have cap (v) (k : v ∈ D) : degIn G Y v + (if v ∈ P.holes G r K t b then 1 else 0) ≤ 4 :=
    (Nat.add_le_add_right (degIn_mono (union_subset_union Subset.rfl sub) v) _).trans
      (ht.degree m sel (sink_again sink path) (lift_path cur path).choose (sub k)).le
  have f := p.frame m sel sink cur dt stuck path old now
    (fun _ k => (Nat.le_add_right ..).trans (cap _ k)) keep
  refine ⟨f,?_⟩
  by_cases col : ColOn G E 4
  · obtain ⟨e,u,l⟩ := col
    obtain ⟨d,paint,_⟩ := f.extend (c := e) ⟨u,l⟩
    refine .inr ⟨Finset.disjoint_left.mpr ?_,fun _ i => f.full paint i,fun _ k => f.extend k⟩
    intro v k j
    have le := cap v (mem_filter.mp k).1
    rw [ite_eq_left j,f.full paint k] at le
    omega
  obtain ⟨W,k,J,l,q,_⟩ := exists_criticalOn col
  have ds := dt.trans (fixed_eq m sel sink path).ge
  have side : Y ⊆ t b := union_subset sdiff_subset (ds.trans (filter_subset ..))
  exact .inl ⟨J,W,⟨k.trans (sdiff_subset.trans (sdiff_subset.trans side)),l,q⟩,k⟩

#print axioms PairRow.test
end ThreeEdges.Support.Policy
