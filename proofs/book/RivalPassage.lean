import PrivatePassage
import SpareContacts

/-! # The rival must use an old exit avoiding the proposed separator -/
namespace ThreeEdges.Support.Policy.Offer
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open ThreeEdges.Boundary.Links
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool} {K : Holds V}
    {Y W D A C : Finset V} {w i j z : V}

variable (o : P.Offer G r K s b w W) (m : Reverse.Minimum G)
    (sel : P.Selected G r K) (p : P.BestPaint G r K s b Y)
    (blank : o.high ∈ s b \ Y)

variable (sink : Sink (P.Move G r K b) s)
    {H : SimpleGraph V} [DecidableRel H.Adj] {U S : Finset V}
include o m sel sink

/-- A path from the old support to a parked fixed contact cannot
escape through a fixed pendant of the old witness. -/
theorem path_exit (le : H ≤ G) (us : U ⊆ s b) (cn : ConnOn H U)
    (old : ∃ y ∈ U, y ∈ W) (endpt : ∃ z ∈ U, z ∈ fixed G s b \ W ∧ G.Adj w z) :
    ∃ y ∈ U, ∃ z ∈ U, H.Adj y z ∧ (y,z) ∈ exitSet G s b W := by
  obtain ⟨y,yi,yw⟩ := old
  obtain ⟨z,zi,f,g⟩ := endpt
  obtain ⟨_,off⟩ := mem_sdiff.mp f
  let F := fixed G s b
  let near v := v ∈ W ∨ ∃ C, Component G F C ∧ v ∈ C ∧ ∃ u ∈ C, u ∈ W
  by_contra no
  have walk (v) (path : Reach H U y v) : v ∈ U ∧ near v := by
    induction path with
    | refl => exact ⟨yi,.inl yw⟩
    | @tail l v _ edge ih =>
      obtain ⟨e,k⟩ := edge
      have a : G.Adj l v := le e
      refine ⟨k,?_⟩
      by_cases yes : v ∈ W
      · exact .inl yes
      have q : ∃ C, Component G F C ∧ l ∈ C ∧ ∃ u ∈ C, u ∈ W := by
        rcases ih.2 with j|j
        · have lf : l ∈ F := by_contra fun n => no
            ⟨l,ih.1,v,k,e,mem_cutEdges.mpr ⟨mem_sdiff.mpr ⟨j,n⟩,mem_sdiff.mpr ⟨us k,yes⟩,a⟩⟩
          obtain ⟨C,h,t⟩ := component_exists G lf
          exact ⟨C,h,t,l,t,j⟩
        exact j
      obtain ⟨C,h,t,u,i,j⟩ := q
      have vf : v ∈ F := mem_filter.mpr ⟨us k,fun rel =>
        yes (fixed_contact m o.ready.domain.cur o.j h.sub h.conn i j t a rel)⟩
      exact .inr ⟨C,h,h.closed l t v vf a,u,i,j⟩
  obtain ⟨C,h,t,u,i,j⟩ := (walk z (cn y yi z zi)).2.resolve_left off
  exact Finset.disjoint_left.mp
    (o.absent m sel sink h.sub h.conn t off g .refl o.away o.j) i j

theorem four_hits (le : H ≤ G) (us : U ⊆ (s b).erase o.high)
    (four : 4 ≤ degIn H U w) :
    (∃ y ∈ U, y ∈ W) ∧ (∃ z ∈ U, z ∈ fixed G s b \ W ∧ G.Adj w z) := by
  obtain ⟨d,next⟩ := o.move_data m sel
  let X := exchange s b o.high w b
  have here : U ⊆ X := by simpa only [X,exchange,↓reduceIte] using
    (us.trans (subset_insert w ((s b).erase o.high)))
  have big : 4 ≤ degIn G U w := four.trans (card_le_card fun _ h =>
    mem_anchors.mpr ⟨(mem_anchors.mp h).1,le (mem_anchors.mp h).2⟩)
  have rw := (d.enters m next).1
  have five : degIn G X w = 5 := ((next.1.1.1 b).1.opposite (m.degree_le _) rw.1 rw.2).1
  constructor
  · by_contra! n
    have dis : Disjoint U (W.erase o.high) :=
      Finset.disjoint_left.mpr fun _ h k => n _ h (mem_of_mem_erase k)
    have old : W.erase o.high ⊆ X := by
      simp only [X,exchange,↓reduceIte]
      exact fun _ h => mem_insert_of_mem (erase_subset_erase _ o.j.sub h)
    have l := degIn_mono (G := G) (union_subset here old) w
    rw [degIn_union dis,five] at l
    have := o.two_stay m sel d
    omega
  by_contra! n
  have dis : Disjoint U (anchors G (fixed G s b \ W) w) :=
    Finset.disjoint_left.mpr fun _ h k => n _ h (mem_anchors.mp k).1 (mem_anchors.mp k).2
  have small := o.three_places m sel sink (d.return_path next .refl) here rw.1 dis
  omega

theorem four_exit (le : H ≤ G) (us : U ⊆ (s b).erase o.high) (cn : ConnOn H U)
    (four : 4 ≤ degIn H U w) :
    ∃ y ∈ U, ∃ z ∈ U, H.Adj y z ∧ (y,z) ∈ exitSet G s b W := by
  have h := o.four_hits m sel sink le us four
  exact o.path_exit m sel sink le (us.trans (erase_subset ..)) cn h.1 h.2

/-- A private split either leaves an obstruction without either spare
or forces a rival route through a genuine exit missing D altogether. -/
theorem rival_exit (le : H ≤ G) (sy : S ⊆ (s b).erase o.high)
    (sub : D ⊆ S) (cap : ∀ z ∈ D, degIn H S z ≤ 4) (conn : ConnOn H D) (ne : D.Nonempty)
    (hi : i ∈ o.pool) (hj : j ∈ o.pool) (diff : i ≠ j)
    (first : Blocked H S D i) (second : Blocked H S D j)
    (out : A ⊆ fixed G s b \ W) (cut : Divide H (S \ D) i A) :
    (∃ (J : SimpleGraph V) (T : Finset V), T ⊆ S ∧ J ≤ H ∧ Witness G (s b) J T ∧
      ∀ q ∈ o.pool, Disjoint T (anchors G (fixed G s b \ W) q)) ∨
    ∃ U, Component H (S \ D) U ∧ 4 ≤ degIn H U j ∧
      ∃ y ∈ U, ∃ z ∈ U, H.Adj y z ∧ (y,z) ∈ exitSet G s b W := by
  by_cases paint : ColOn H S 4
  · obtain ⟨U,u,four⟩ := o.other_four m sel sink le sy paint sub cap conn ne
      hi hj diff first second out cut
    exact .inr ⟨U,u,four,(o.sibling j hj).four_exit m sel sink le
      (u.sub.trans (sdiff_subset.trans sy)) u.conn four⟩
  obtain ⟨T,t,J,h,crit,_⟩ := exists_criticalOn paint
  have f : Witness G (s b) J T :=
    ⟨t.trans (sy.trans (erase_subset ..)),h.trans le,crit⟩
  refine .inl ⟨J,T,t,h,f,fun q k => Finset.disjoint_left.mpr ?_⟩
  intro z l g
  obtain ⟨n,e⟩ := mem_anchors.mp g
  obtain ⟨C,c,a⟩ := component_exists G (mem_sdiff.mp n).1
  let r' := o.sibling q k
  exact Finset.disjoint_left.mp
    (r'.absent m sel sink c.sub c.conn a (mem_sdiff.mp n).2 e .refl r'.away f) a l

#print axioms rival_exit
end ThreeEdges.Support.Policy.Offer
