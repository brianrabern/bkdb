import SinkCover

/-! # The same spare across different blank components -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool} {K : Holds V}
    {C B Q : Finset V} {x i : V} {c : V → ℕ}

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s) (opt : P.FewBlanks G r K s b B c)
include m sel sink opt

/-- As soon as a move puts a hole in the fixed component of a blank,
keeping the same blanks at the new position is impossible. -/
theorem FewBlanks.blocked (a : P.Opens G r K s b C x i)
    (sub : C ⊆ fixed G s b) (conn : ConnOn G C) (hit : ¬ Disjoint C B) :
    ¬ ColOn G (insert i ((s b \ B).erase x)) 4 := by
  let t := exchange s b x i
  have path := ReflTransGen.single a.step
  have same := fixed_eq m sel sink path
  obtain ⟨z,k,l⟩ := not_disjoint_iff.mp hit
  have bad : ¬ ColOn G (t b \ B.erase z) 4 := fun p =>
    (card_erase_lt_of_mem l).not_ge (opt.least t path _
      ((erase_subset ..).trans (opt.sub.trans same.ge)) p)
  obtain ⟨W,w,J,j,q,_⟩ := exists_criticalOn bad
  have f : Witness G (t b) J W := ⟨w.trans sdiff_subset,j,q⟩
  have off : z ∉ W := fun h => a.2.2
    (component_clear m sel (sink_again sink path) (sub.trans same.ge) conn k ⟨J,W,f,h⟩)
  intro paint
  apply f.critical.bad
  refine colOn_of_subgraph paint ?_ (fun _ _ _ _ e => j e)
  intro v h
  obtain ⟨u,n⟩ := mem_sdiff.mp (w h)
  simp only [t,exchange,↓reduceIte,mem_insert] at u
  rcases u with rfl|g
  · exact mem_insert_self ..
  exact mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp g).1,
    mem_sdiff.mpr ⟨mem_of_mem_erase g,fun p =>
      n (mem_erase.mpr ⟨fun e => off (e ▸ h),p⟩)⟩⟩)

/-- Count each departure once, even if different departures open
different fixed components of different witnesses. -/
theorem FewBlanks.simultaneous (non : Q.Nonempty)
    (moves : ∀ x ∈ Q, ∃ C ⊆ fixed G s b, ConnOn G C ∧ ¬ Disjoint C B ∧
      P.Opens G r K s b C x i) :
    Q.card ≤ 2 ∧ range 4 ⊆ (anchors G ((s b \ B) \ Q) i).image c ∧
      Q.image c ⊆ (anchors G (P.holes G r K s b \ B) i).image c ∧
      (Q.card = 2 → Disjoint (anchors G (s b) i) B) := by
  choose! C sub conn hit a using moves
  have data (v) (l : v ∈ Q) := (a v l).data m
  have inc (v) (l : v ∈ Q) : v ∈ s b \ B :=
    mem_sdiff.mpr ⟨(data v l).1.1,fun h => (mem_filter.mp (opt.sub h)).2 (data v l).1⟩
  have inj : Set.InjOn c ↑Q := by
    intro v l u k eq
    by_contra ne
    obtain ⟨J,dec,W,d⟩ := (a v l).1
    exact opt.paint.valid _ (inc v l) _ (inc u k)
      ((d.meets m sel (data u k).1 (Ne.symm ne)).mpr (data u k).2.1) eq
  obtain ⟨u,k⟩ := non
  have all := common_four (fun g => (data u k).2.2.1 (mem_sdiff.mp g).1)
    opt.paint ⟨u,k⟩ inj (fun v l => opt.blocked m sel sink (a v l) (sub v l) (conn v l) (hit v l))
  let N := anchors G ((s b \ B) \ Q) i
  have four : 4 ≤ N.card := (card_range 4).ge.trans ((card_le_card all).trans card_image_le)
  have qs : Q ⊆ anchors G (s b) i := fun v l => mem_anchors.mpr
    ⟨(data v l).1.1,(data v l).2.1⟩
  have ns : N ⊆ anchors G (s b) i := filter_subset_filter _ (sdiff_subset.trans sdiff_subset)
  have dis : Disjoint Q N := disjoint_left.mpr fun _ l g =>
    (mem_sdiff.mp (mem_anchors.mp g).1).2 l
  have size := card_le_card (union_subset qs ns)
  have cap : (anchors G (s b) i).card ≤ 6 := (data u k).2.2.2
  rw [card_union_of_disjoint dis] at size
  refine ⟨by omega,all,?_,?_⟩
  · intro z hz
    obtain ⟨y,l,rfl⟩ := mem_image.mp hz
    obtain ⟨v,vl,eq⟩ := mem_image.mp (all (mem_range.mpr (opt.paint.bound _ (inc y l))))
    obtain ⟨g,iv⟩ := mem_anchors.mp vl
    obtain ⟨ve,off⟩ := mem_sdiff.mp g
    have miss : ¬ G.Adj v y := fun e => opt.paint.valid _ ve _ (inc y l) e eq
    obtain ⟨J,dec,W,d⟩ := (a y l).1
    have vf : v ∈ fixed G s b := mem_filter.mpr ⟨(mem_sdiff.mp ve).1,fun rel =>
      miss ((d.meets m sel rel (fun e => off (e ▸ l))).mpr iv).symm⟩
    have gain := d.step_degree m v
    rw [ite_eq_left iv.symm,ite_eq_right miss] at gain
    exact mem_image.mpr ⟨v,mem_anchors.mpr ⟨mem_sdiff.mpr
      ⟨mem_hole_iff.mpr ⟨vf,_,.single (a y l).step,by omega⟩,(mem_sdiff.mp ve).2⟩,iv⟩,eq⟩
  intro two
  have eq := eq_of_subset_of_card_le (union_subset qs ns)
    (by rw [card_union_of_disjoint dis]; omega)
  rw [← eq]
  apply Finset.disjoint_left.mpr
  intro v h
  rcases mem_union.mp h with l|l
  · exact (mem_sdiff.mp (inc v l)).2
  exact (mem_sdiff.mp (mem_sdiff.mp (mem_anchors.mp l).1).1).2

#print axioms FewBlanks.simultaneous
end ThreeEdges.Support.Policy
