import SinkDoors

/-! # The two-departure constraint at a fixed component -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t u : Sides V} {b : Bool} {K : Holds V}
    {C D A B Q R W T : Finset V} {v w x y z i : V}
    {J : SimpleGraph V} [DecidableRel J.Adj] {c : V → ℕ}

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s)
    (h : P.Trim G r K s b D) (comp : Component G D C)
    (bad : ∀ t, ReflTransGen (P.Move G r K b) s t → ¬ ColOn G (slice G t b D) 4)
    (non : Q.Nonempty) (moves : ∀ x ∈ Q, P.Opens G r K s b C x i)
    (col : FourOn G (withoutPart G s b D C) c)

include m sel moves col in
theorem opening_inj : Set.InjOn c ↑Q := by
  have inc (u) (k : u ∈ Q) : u ∈ withoutPart G s b D C := by
    have r := ((moves _ k).data m).1
    exact mem_union_left _ (mem_sdiff.mpr ⟨r.1,fun f => (mem_filter.mp f).2 r⟩)
  intro u l v k eq
  by_contra ne
  obtain ⟨J,dec,W,d⟩ := (moves u l).1
  have a := (moves v k).data m
  exact col.valid _ (inc u l) _ (inc v k) ((d.meets m sel a.1 (Ne.symm ne)).mpr a.2.1) eq

include m sel sink h comp bad non moves col

theorem spare_palette :
    range 4 ⊆ (anchors G (withoutPart G s b D C \ Q) i).image c := by
  obtain ⟨x,k⟩ := non
  have inc : withoutPart G s b D C ⊆ s b :=
    union_subset sdiff_subset ((sdiff_subset.trans h.sub).trans (filter_subset ..))
  exact common_four (fun l => ((moves x k).data m).2.2.1 (inc l)) col ⟨x,k⟩
    (opening_inj m sel moves col) (fun _ k =>
      (moves _ k).blocked m sel sink h comp (bad _ (.single (moves _ k).step)))

/-- Each departure forces a different hole of its own colour.
At equality the four remaining neighbours are rainbow in every
colouring of the common exterior. No edge to C remains. -/
theorem two_openings :
    Q.card ≤ 2 ∧
    Q.image c ⊆ (anchors G ((D \ C) ∩ P.holes G r K s b) i).image c ∧
    (Q.card = 2 →
      (anchors G (withoutPart G s b D C \ Q) i).card = 4 ∧
      Set.InjOn c ↑(anchors G (withoutPart G s b D C \ Q) i) ∧
      ∀ v ∈ C, ¬ G.Adj i v) := by
  let E := withoutPart G s b D C
  let N := anchors G (E \ Q) i
  have es : E ⊆ s b := union_subset sdiff_subset ((sdiff_subset.trans h.sub).trans (filter_subset ..))
  have all : range 4 ⊆ N.image c := spare_palette m sel sink h comp bad non moves col
  have four : 4 ≤ (N.image c).card := (card_range 4).ge.trans (card_le_card all)
  have le : (N.image c).card ≤ N.card := card_image_le
  have qs : Q ⊆ anchors G (s b) i := fun _ l => mem_anchors.mpr
    ⟨((moves _ l).data m).1.1,((moves _ l).data m).2.1⟩
  have ns : N ⊆ anchors G (s b) i := filter_subset_filter _ (sdiff_subset.trans es)
  have dis : Disjoint Q N := disjoint_left.mpr fun _ k l =>
    (mem_sdiff.mp (mem_anchors.mp l).1).2 k
  obtain ⟨x,k⟩ := non
  have cap : (anchors G (s b) i).card ≤ 6 := ((moves x k).data m).2.2.2
  have size := card_le_card (union_subset qs ns)
  rw [card_union_of_disjoint dis] at size
  refine ⟨by omega,?_,fun two => ⟨by change N.card = 4; omega,
    card_image_iff.mp (by change (N.image c).card = N.card; omega),?_⟩⟩
  · intro a g
    obtain ⟨y,l,rfl⟩ := mem_image.mp g
    have r := ((moves y l).data m).1
    have ye : y ∈ E := mem_union_left _ (mem_sdiff.mpr ⟨r.1,fun f => (mem_filter.mp f).2 r⟩)
    obtain ⟨v,vl,eq⟩ := mem_image.mp (all (mem_range.mpr (col.bound _ ye)))
    obtain ⟨u,iv⟩ := mem_anchors.mp vl
    obtain ⟨ve,off⟩ := mem_sdiff.mp u
    have miss : ¬ G.Adj v y := fun e => col.valid _ ve _ ye e eq
    obtain ⟨J,dec,W,d⟩ := (moves y l).1
    have vd : v ∈ D \ C := by
      rcases mem_union.mp ve with q|q
      · have rel : Release G (s b) v := by_contra fun a =>
          (mem_sdiff.mp q).2 (mem_filter.mpr ⟨es ve,a⟩)
        exact (miss ((d.meets m sel rel (fun e => off (e ▸ l))).mpr iv).symm).elim
      exact q
    have gain := d.step_degree m v
    rw [ite_eq_left iv.symm,ite_eq_right miss] at gain
    exact mem_image.mpr ⟨v,mem_anchors.mpr ⟨mem_inter.mpr ⟨vd,mem_hole_iff.mpr
      ⟨h.sub (mem_sdiff.mp vd).1,_,.single (moves y l).step,by omega⟩⟩,iv⟩,eq⟩
  have eq := eq_of_subset_of_card_le (union_subset qs ns) (by rw [card_union_of_disjoint dis]; omega)
  intro v vc e
  have vf := h.sub (comp.sub vc)
  have l := eq.ge (mem_anchors.mpr ⟨(mem_filter.mp vf).1,e⟩)
  rcases mem_union.mp l with a|a
  · exact (mem_filter.mp vf).2 ((moves v a).data m).1
  rcases mem_union.mp (mem_sdiff.mp (mem_anchors.mp a).1).1 with u|u
  · exact (mem_sdiff.mp u).2 vf
  exact (mem_sdiff.mp u).2 vc

#print axioms spare_palette
#print axioms two_openings
end ThreeEdges.Support.Policy
