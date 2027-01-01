import AvoidSmall
import WitnessUnion

/-! # All offered departures simultaneously avoid all small minimal obstructions -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t : Sides V} {b : Bool} {K : Holds V}
    {C D A B Q R W T : Finset V} {v w x y z i : V}
    {J : SimpleGraph V} [DecidableRel J.Adj]

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s)

omit [DecidableRel J.Adj] in
include m sel in
/-- At a single position, a witness meeting a support with at
most three exits lies entirely in it. -/
theorem overlap_inside (cur : (P.chosen G r).current K s)
    (j : Witness G (s b) J W) {F : SimpleGraph V} (f : Witness G (s b) F T)
    (few : exits G s b T T ≤ 3) (hit : (W ∩ T).Nonempty) : W ⊆ T := by
  by_contra no
  have base : Base G (s b) (· ∈ T) := fun _ k => ⟨F,T,f,k,fun _ h => h⟩
  have pay := base.pays m sel cur (witness_linked j) hit no
  have le := pay.trans (card_filter_le ..)
  rw [exitSet,card_cutEdges] at le
  unfold exits at few
  omega

include m sel sink

/-- In the absence of a new small support through the imported
vertex, precisely the supports containing the departure disappear. -/
theorem Offer.small_after (o : P.Offer G r K s b i W)
    (no : ¬ Introduces G s b o.high i) :
    smallSupports G (o.afterSwap i) b =
      (smallSupports G s b).filter fun T => o.high ∉ T := by
  have path := ReflTransGen.single (o.choose_spare m sel o.spare)
  obtain ⟨d,next⟩ := o.move_data m sel
  have same {T : Finset V} (a : T ⊆ s b) (c : T ⊆ o.afterSwap i b) :=
    exits_invariant m sel sink .refl path d.cur next a c
  ext T
  rw [mem_filter]
  constructor
  · intro k
    have off : i ∉ T := fun h => no ⟨T,k,h⟩
    obtain ⟨c,bad,few⟩ := mem_small.mp k
    have sub : T ⊆ (s b).erase o.high := by
      intro v l
      have g := c l
      simp only [Offer.afterSwap,exchange,↓reduceIte] at g
      exact (mem_insert.mp g).resolve_left (fun h => off (h ▸ l))
    have a := sub.trans (erase_subset ..)
    exact ⟨mem_small.mpr ⟨a,bad,(same a c).le.trans few⟩,fun t => notMem_erase _ _ (sub t)⟩
  rintro ⟨k,off⟩
  obtain ⟨a,bad,few⟩ := mem_small.mp k
  have c : T ⊆ o.afterSwap i b := by
    intro v l
    have n : v ≠ o.high := fun h => off (h ▸ l)
    simp [Offer.afterSwap,exchange,n,a l]
  exact mem_small.mpr ⟨c,bad,(same a c).ge.trans few⟩

/-- A single position works for every support and every offered row.
The small obstruction need not be the one authorizing the departure. -/
theorem simultaneous_avoidance :
    ∃ t, ReflTransGen (P.Move G r K b) s t ∧ Sink (P.Move G r K b) t ∧
      ∀ (W : Finset V) (i : V) (o : P.Offer G r K t b i W),
        (∀ T ∈ smallSupports G t b, Disjoint W T ∧
          ∀ v ∈ T, v ∈ fixed G t b → ¬ G.Adj v o.high) ∧
        ∃ j ∈ o.pool, ∀ k ∈ o.pool, k ≠ j →
          smallSupports G (o.afterSwap k) b = smallSupports G t b := by
  classical
  let L := univ.filter fun t => ReflTransGen (P.Move G r K b) s t
  obtain ⟨t,h,low⟩ := exists_min_image L (fun t => (smallSupports G t b).card)
    ⟨s,mem_filter.mpr ⟨mem_univ _,.refl⟩⟩
  have path := (mem_filter.mp h).2
  have term := sink_again sink path
  refine ⟨t,path,term,?_⟩
  intro W i o
  have preserve (k) (l : k ∈ o.pool) (no : ¬ Introduces G t b o.high k) :
      smallSupports G (o.afterSwap k) b = smallSupports G t b := by
    have le := low _ (mem_filter.mpr ⟨mem_univ _,path.tail (o.choose_spare m sel l)⟩)
    exact eq_of_subset_of_card_le
      (((o.sibling k l).small_after m sel term no).le.trans (filter_subset ..)) le
  obtain ⟨j,l,no⟩ := o.avoids_small m sel term
  have eq := (preserve j l no).symm.trans ((o.sibling j l).small_after m sel term no)
  constructor
  · intro T k
    have off : o.high ∉ T := (mem_filter.mp (eq.le k)).2
    obtain ⟨sub,bad,_⟩ := mem_small.mp k
    obtain ⟨J,_,f⟩ := bad.realise sub
    have d := (o.move_data m sel).1
    constructor
    · by_contra hit
      have inside := overlap_inside m sel d.cur o.j f (mem_small.mp k).2.2
        (not_disjoint_iff_nonempty_inter.mp hit)
      exact off (inside o.first.1)
    intro v vt vf adj
    exact off (fixed_keeps m sel d.cur d.cur .refl f f vt vt vf (o.j.sub o.first.1)
      (.inr (d.source m)) adj)
  by_cases hit : ∃ j ∈ o.pool, Introduces G t b o.high j
  · obtain ⟨u,k,a⟩ := hit
    exact ⟨u,k,fun w g ne => preserve w g fun p =>
      ne ((o.sibling u k).unique_introduction m sel term g a p).symm⟩
  exact ⟨i,o.spare,fun w g _ => preserve w g fun p => hit ⟨w,g,p⟩⟩

#print axioms simultaneous_avoidance
end ThreeEdges.Support.Policy
