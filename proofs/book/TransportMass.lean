import TransportMap

/-! # Exact conservation of exits less holes -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t : Sides V} {b : Bool} {K : Holds V}
    {C D A B Q R W T : Finset V} {v w x y z i : V}
    {J : SimpleGraph V} [DecidableRel J.Adj]

variable {p : V → V} {F : SimpleGraph V}
    (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s) (path : ReflTransGen (P.Move G r K b) s t)
    (cur : (P.chosen G r).current K s) (now : (P.chosen G r).current K t)
    (q : Projection G s t b p)

variable (base : Base G (s b) (· ∈ W)) (sub : W ⊆ s b)

/-- Ordered edges within W starting at a release. -/
noncomputable def innerEdges (G : SimpleGraph V) [DecidableRel G.Adj] (s : Sides V) (b : Bool) (W : Finset V) :=
  cutEdges G (W \ fixed G s b) W

include m cur in
theorem inner_total (w : W ⊆ s b) :
    (innerEdges G s b W).card + exits G s b W W = (W \ fixed G s b).card * 5 := by
  rw [innerEdges,card_cutEdges,exits]
  have eq : crossing G (W \ fixed G s b) W + crossing G (W \ fixed G s b) (s b \ W) =
      crossing G (W \ fixed G s b) (s b) := by
    unfold crossing
    rw [← sum_union disjoint_sdiff,union_sdiff_of_subset w]
  rw [eq,crossing_comm,← smul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro v k
  obtain ⟨l,n⟩ := mem_sdiff.mp k
  have rel : Release G (s b) v := by_contra fun h => n (mem_filter.mpr ⟨w l,h⟩)
  exact ((cur.1.1.1 b).1.opposite (m.degree_le _) rel.1 rel.2).1

omit [Fintype V] in
private theorem inner_split (w : W ⊆ s b)
    (closed : ∀ v ∈ W ∩ fixed G s b, ∀ y ∈ releaseSetAt G s b, G.Adj v y → y ∈ W) :
    (innerEdges G s b W).card =
    crossing G (W \ fixed G s b) (W \ fixed G s b) +
    crossing G (releaseSetAt G s b) (W ∩ fixed G s b) := by
  have split : W = W \ fixed G s b ∪ W ∩ fixed G s b := (sdiff_union_inter ..).symm
  rw [innerEdges,card_cutEdges]
  conv_lhs => rhs; rw [split]
  unfold crossing
  rw [sum_union (disjoint_sdiff.symm.mono_right inter_subset_right)]
  congr 1
  apply sum_congr rfl
  intro v k
  unfold degIn
  congr 1
  ext y
  simp only [mem_anchors,mem_sdiff,releaseSetAt]
  exact ⟨fun h => ⟨⟨w h.1.1,h.1.2⟩,h.2⟩,fun h =>
    ⟨⟨closed _ k _ (mem_sdiff.mpr h.1) h.2,h.1.2⟩,h.2⟩⟩

include m cur base in
theorem Base.keeps_release (k : v ∈ W ∩ fixed G s b) (l : y ∈ releaseSetAt G s b)
    (e : G.Adj v y) : y ∈ W := by
  obtain ⟨u,f⟩ := mem_inter.mp k
  obtain ⟨I,T,j,h,inc⟩ := base v u
  obtain ⟨a,n⟩ := mem_sdiff.mp l
  exact inc _ (release_closed m cur j h f (by_contra fun r => n (mem_filter.mpr ⟨a,r⟩)) e)

include q
omit [Fintype V] in
theorem Projection.shadow_fixed :
    shadow (t b) p W ∩ fixed G t b = W ∩ fixed G s b := by
  ext v
  by_cases f : v ∈ fixed G t b
  · simp [shadow,← q.same,f,(mem_filter.mp f).1,q.pin_fixed f]
  simp [← q.same,f]

omit [Fintype V] in
theorem Projection.inner_sub (base : Base G (s b) (· ∈ W)) :
    (innerEdges G t b (shadow (t b) p W)).image (Prod.map p p) ⊆ innerEdges G s b W := by
  intro e k
  obtain ⟨i,h,rfl⟩ := mem_image.mp k
  obtain ⟨a,d,g⟩ := mem_cutEdges.mp h
  have u := mem_shadow.mp (mem_sdiff.mp a).1
  obtain ⟨v,l⟩ := mem_shadow.mp d
  refine mem_cutEdges.mpr ⟨q.in_shadow a,l,q.edge _ u.1
    (fun f => ((mem_sdiff.mp a).2 f).elim) _ v ?_ g⟩
  intro f
  rw [q.pin_fixed f] at l
  obtain ⟨I,T,j,y,_⟩ := base _ l
  exact ⟨I,T,j,y⟩

include m sel sink path sub

theorem Projection.rr :
    crossing G (shadow (t b) p W \ fixed G t b) (shadow (t b) p W \ fixed G t b) =
      crossing G (W \ fixed G s b) (W \ fixed G s b) := by
  let R := shadow (t b) p W \ fixed G t b
  have st : R ⊆ t b := sdiff_subset.trans (filter_subset ..)
  have img := q.shadow_release m sel sink path sub
  rw [← card_cutEdges,← card_cutEdges,← card_image_of_injOn (pairs_inj q.inj st st)]
  congr 1
  ext e
  constructor
  · intro h
    obtain ⟨i,k,rfl⟩ := mem_image.mp h
    obtain ⟨u,v,g⟩ := mem_cutEdges.mp k
    exact mem_cutEdges.mpr ⟨q.in_shadow u,q.in_shadow v,q.edge _ (st u)
      (fun f => ((mem_sdiff.mp u).2 f).elim) _ (st v) (fun f => ((mem_sdiff.mp v).2 f).elim) g⟩
  intro h
  obtain ⟨u,v,g⟩ := mem_cutEdges.mp h
  obtain ⟨x,a,hx⟩ := mem_image.mp (img.ge u)
  obtain ⟨y,c,hy⟩ := mem_image.mp (img.ge v)
  rw [← hx,← hy] at g
  exact mem_image.mpr ⟨(x,y),mem_cutEdges.mpr ⟨a,c,q.reflect m sel sink path (st a) (st c)
    (fun f => ((mem_sdiff.mp a).2 f).elim) (fun f => ((mem_sdiff.mp c).2 f).elim) g⟩,
    Prod.ext hx hy⟩

include cur base

theorem Projection.inner_mass :
    (innerEdges G t b (shadow (t b) p W)).card + (W ∩ P.holes G r K t b).card =
      (innerEdges G s b W).card := by
  have closed (v) (k : v ∈ shadow (t b) p W ∩ fixed G t b) (y) (l : y ∈ releaseSetAt G t b)
      (e : G.Adj v y) : y ∈ shadow (t b) p W := by
    obtain ⟨u,f⟩ := mem_inter.mp k
    have h := (mem_shadow.mp u).2
    rw [q.pin_fixed f] at h
    obtain ⟨I,T,j,a,_⟩ := base v h
    have g := q.edge _ (mem_filter.mp f).1 (fun _ => ⟨I,T,j,a⟩) _ (mem_sdiff.mp l).1
      (fun r => ((mem_sdiff.mp l).2 r).elim) e
    rw [q.pin_fixed f] at g
    exact mem_shadow.mpr ⟨(mem_sdiff.mp l).1,base.keeps_release m cur
      (mem_inter.mpr ⟨h,q.same.le f⟩) (q.in_release l) g⟩
  rw [inner_split (show shadow (t b) p W ⊆ t b from filter_subset ..) closed,inner_split sub (fun _ k _ l => base.keeps_release m cur k l),
    q.rr m sel sink path sub,q.shadow_fixed,add_assoc]
  congr 1
  have eq : W ∩ P.holes G r K t b = (W ∩ fixed G s b).filter fun v => v ∈ P.holes G r K t b := by
    ext v
    simp only [mem_inter,mem_filter]
    exact ⟨fun h => ⟨⟨h.1,q.same.le (mem_filter.mp h.2).1⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  have num : (W ∩ P.holes G r K t b).card =
      ∑ v ∈ W ∩ fixed G s b, if v ∈ P.holes G r K t b then 1 else 0 := by
    rw [eq,sum_boole]; simp
  rw [num]
  unfold crossing
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro v k
  obtain ⟨u,f⟩ := mem_inter.mp k
  obtain ⟨I,T,j,l,_⟩ := base v u
  have no : v ∉ P.holes G r K s b := by
    intro g
    obtain ⟨_,a,h,gt⟩ := mem_filter.mp g
    exact gt.not_ge (seen_top m sel sink h f ⟨I,T,j,l⟩)
  have split (a : Sides V) : degIn G (a b) v =
      degIn G (fixed G a b) v + degIn G (releaseSetAt G a b) v := by
    rw [releaseSetAt,← degIn_union disjoint_sdiff,union_sdiff_of_subset
      (show fixed G a b ⊆ a b from filter_subset ..)]
  have h := degree_plus_hole m sel sink path f
  rw [ite_eq_right no,split s,split t,q.same] at h
  omega

include now in
theorem Projection.exits_shadow :
    exits G t b (shadow (t b) p W) (shadow (t b) p W) =
      exits G s b W W + (W ∩ P.holes G r K t b).card := by
  have h := q.inner_mass m sel sink path cur base sub
  have a := inner_total m cur sub
  have c := inner_total m now (show shadow (t b) p W ⊆ t b from filter_subset ..)
  have eq := q.shadow_release m sel sink path sub
  have num := congrArg Finset.card eq
  rw [card_image_of_injOn (q.inj.mono (by exact_mod_cast
    (show shadow (t b) p W \ fixed G t b ⊆ t b from sdiff_subset.trans (filter_subset ..))))] at num
  rw [num] at c
  omega

#print axioms Projection.exits_shadow
end ThreeEdges.Support.Policy
