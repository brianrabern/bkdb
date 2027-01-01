import SinkTransport

/-! # Carry the entire row into every witness at another position -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t u : Sides V} {b : Bool} {K : Holds V}
    {D A B Q R Z W F : Finset V} {v w x y z i : V} {c : V → ℕ}

variable {a : ℕ} {d : V → ℕ} (p : PairRow G s b D Q i c a)

omit [Fintype V] in
theorem PairRow.old (p : PairRow G s b D Q i c a) (df : D ⊆ fixed G s b) :
    FourOn G (attached G D Q) c := by
  have inc : attached G D Q ⊆ slice G s b D \ Q := fun _ k =>
    mem_sdiff.mpr ⟨mem_union_right _ (mem_filter.mp k).1,
      fun j => (mem_sdiff.mp (p.row.in_releases j)).2 (df (mem_filter.mp k).1)⟩
  exact ⟨fun _ j => p.exterior.bound _ (inc j),
    fun _ j _ l => p.exterior.valid _ (inc j) _ (inc l)⟩

omit [Fintype V] in
theorem PairRow.restore_row {Y : Finset V} (p : PairRow G s b D Q i c a)
    (q : RowFrame G D Q Y) (paint : FourOn G (Y \ Q) d)
    (mono : ∀ z ∈ Q.biUnion (anchors G D), d z = a) (k : x ∈ Q) :
    ColOn G (Y.erase x) 4 := by
  obtain ⟨f,h,keep⟩ := p.turn _ k
  let e v := if v ∈ Q then f v else d v
  have back (v) (l : v ∈ Y.erase x) (j : v ∈ Q) : v ∈ (slice G s b D).erase x :=
    mem_erase.mpr ⟨(mem_erase.mp l).1,mem_union_left _ (p.row.in_releases j)⟩
  have cross (v) (l : v ∈ Y.erase x) (j : v ∈ Q) (u) (r : u ∈ Y.erase x)
      (n : u ∉ Q) (edge : G.Adj v u) : f v ≠ d u := by
    have i := (q.ext _ j).le (mem_anchors.mpr ⟨mem_sdiff.mpr ⟨mem_of_mem_erase r,n⟩,edge⟩)
    have ud := (mem_anchors.mp i).1
    rw [mono _ (mem_biUnion.mpr ⟨v,j,i⟩),← p.mono v j u i,← keep _ ud]
    exact h.valid _ (back v l j) _ (mem_erase.mpr ⟨(mem_erase.mp r).1,mem_union_right _ ud⟩) edge
  refine ⟨e,fun v l => ?_,fun v l u r edge => ?_⟩
  · unfold e
    split_ifs with j
    · exact h.bound _ (back v l j)
    exact paint.bound _ (mem_sdiff.mpr ⟨mem_of_mem_erase l,j⟩)
  unfold e
  split_ifs with j n n
  · exact h.valid _ (back v l j) _ (back u r n) edge
  · exact cross _ l j _ r n edge
  · exact (cross _ r n _ l j edge.symm).symm
  exact paint.valid _ (mem_sdiff.mpr ⟨mem_of_mem_erase l,j⟩)
    _ (mem_sdiff.mpr ⟨mem_of_mem_erase r,n⟩) edge

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s) (cur : (P.chosen G r).current K s)
    (path : ReflTransGen (P.Move G r K b) s t)
    (h : P.Trim G r K s b F) (sub : D ⊆ F)
    (stop : Stuck G s b D) (now : Stuck G t b D) (keep : Q ⊆ t b)
include m sel sink cur path h sub stop now keep p

/-- No bound on the distance between the positions. One colouring
test suffices for every critical witness on the retained side. -/
theorem PairRow.common :
    let Y := slice G t b D
    let E := (Y \ Q) \ attached G D Q
    ∀ S ⊆ E, (∑ x ∈ S, if degIn G E x = 3 then 2 else (1 : ℕ)) < 4 →
      ∀ d, FourOn G E d →
      (∀ v ∈ attached G D Q, ∀ y ∈ E, G.Adj v y → c v = d y → y ∈ S) →
      ∀ J W, Witness G (t b) J W → W ⊆ Y → Q ⊆ W := by
  intro Y E S se small f col cover
  have frame := (p.test m sel sink cur path h sub stop now keep).1
  have df := sub.trans h.sub
  have dt := df.trans (fixed_eq m sel sink path).ge
  have side : Y ⊆ t b := union_subset sdiff_subset (dt.trans (filter_subset ..))
  have cap (v) (l : v ∈ S) : degIn G (Y \ Q) v ≤ 5 := by
    have i := (mem_sdiff.mp (se l)).1
    rcases mem_union.mp (mem_sdiff.mp i).1 with k|k
    · have r : Release G (t b) v := by_contra fun n =>
        (mem_sdiff.mp k).2 (mem_filter.mpr ⟨(mem_sdiff.mp k).1,n⟩)
      have next := (lift_path cur path).choose
      exact (degIn_mono (sdiff_subset.trans side) v).trans
        ((next.1.1.1 b).1.opposite (m.degree_le _) r.1 r.2).1.le
    exact (degIn_mono sdiff_subset v).trans ((frame.low _ k).trans (by decide))
  have mono (z) (l : z ∈ Q.biUnion (anchors G D)) : c z = a := by
    obtain ⟨u,k,j⟩ := mem_biUnion.mp l
    exact p.mono _ k _ j
  obtain ⟨d,paint,_,same⟩ := frame.transport (p.old df) mono se cap small col cover
  intro J W j w x k
  by_contra n
  exact j.critical.bad (colOn_of_subgraph (p.restore_row frame paint same k)
    (fun _ l => mem_erase.mpr ⟨fun e => n (e ▸ l),w l⟩) (fun _ _ _ _ e => j.edges e))

/-- Even one witness missing just one seat forces all four colours
at the arrival after deleting the entire attached region. -/
theorem PairRow.rainbow {J : SimpleGraph V}
    (one : (t b).erase w ⊆ s b) (inE : w ∈ ((slice G t b D \ Q) \ attached G D Q))
    (j : Witness G (t b) J W) (inside : W ⊆ slice G t b D) (miss : ¬ Q ⊆ W) :
    range 4 ⊆ (anchors G ((slice G t b D \ Q) \ attached G D Q) w).image c := by
  let E := ((slice G t b D \ Q) \ attached G D Q)
  have df := sub.trans h.sub
  have same := fixed_eq m sel sink path
  have inc : E.erase w ⊆ slice G s b D \ Q := by
    intro v l
    obtain ⟨n,k⟩ := mem_erase.mp l
    obtain ⟨i,out⟩ := mem_sdiff.mp (mem_sdiff.mp k).1
    refine mem_sdiff.mpr ⟨?_,out⟩
    rcases mem_union.mp i with r|d
    · exact mem_union_left _ (mem_sdiff.mpr ⟨one (mem_erase.mpr ⟨n,(mem_sdiff.mp r).1⟩),
        fun a => (mem_sdiff.mp r).2 (same.ge a)⟩)
    exact mem_union_right _ d
  have paint : FourOn G (E.erase w) c := ⟨fun _ l => p.exterior.bound _ (inc l),
    fun _ l _ k => p.exterior.valid _ (inc l) _ (inc k)⟩
  intro a l
  by_contra no
  have add := Paint.extend paint (notMem_erase w E) (mem_range.mp l) (fun v k e r =>
    no (mem_image.mpr ⟨v,mem_anchors.mpr ⟨mem_of_mem_erase k,e⟩,r⟩))
  rw [insert_erase inE] at add
  apply miss
  refine p.common m sel sink cur path h sub stop now keep {w} (singleton_subset_iff.mpr inE)
    (by rw [sum_singleton]; split <;> decide) _ add ?_ J W j inside
  intro v r y k e z
  by_contra n
  have yn : y ≠ w := fun b => n (mem_singleton.mpr b)
  have vd := (mem_filter.mp r).1
  have old : v ∈ slice G s b D \ Q := mem_sdiff.mpr ⟨mem_union_right _ vd,
    fun i => (mem_sdiff.mp (p.row.in_releases i)).2 (df vd)⟩
  exact p.exterior.valid _ old _ (inc (mem_erase.mpr ⟨yn,k⟩)) e (by simpa [yn] using z)

#print axioms PairRow.common
#print axioms PairRow.rainbow
end ThreeEdges.Support.Policy
