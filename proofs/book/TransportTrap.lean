import TransportFive
import UnseenOffers

/-! # Two exits or a private hole for every spare -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t : Sides V} {b : Bool} {K : Holds V}
    {C D A B Q R W T : Finset V} {v w x y z i : V}
    {J : SimpleGraph V} [DecidableRel J.Adj]

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s) (o : P.Offer G r K s b i W)
include m sel sink o

/-- Cut the return *after* deleting the spare. The surrounding
set only has to keep fixed neighbours. It may be colourable. -/
theorem Offer.confined (g : P.Guard G r K s b A) (sub : W ⊆ A)
    (few : exits G s b A A < 2) (j : Witness G (o.afterSwap i b) J T) (it : i ∈ T) :
    T.erase i ⊆ A := by
  have a := o.single_entry m sel sink j it
  let B := T.erase i \ A
  by_contra no
  obtain ⟨v,k,h⟩ := (o.both m sel sink j it).1
  have lo := a.crossing_bound m (n := 2) (.inl le_rfl)
    (show B ⊆ T.erase i from sdiff_subset) (sdiff_nonempty.mpr no)
    ⟨v,mem_sdiff.mpr ⟨k,fun t => (mem_sdiff.mp t).2 (sub h)⟩⟩
  apply few.not_ge
  rw [exits,← card_cutEdges]
  apply lo.trans
  apply card_le_card
  intro e p
  obtain ⟨x,y,d⟩ := mem_cutEdges.mp p
  obtain ⟨l,u⟩ := mem_sdiff.mp x
  obtain ⟨r,z⟩ := mem_sdiff.mp y
  have inside : e.1 ∈ A := by_contra fun n => u (mem_sdiff.mpr ⟨l,n⟩)
  have free : e.1 ∉ fixed G s b := by
    intro f
    apply z
    apply g.stay _ inside f _ (a.rest r) (j.edges d)
    by_cases c : e.2 ∈ fixed G s b
    · exact .inr ⟨_,a.path,a.now,J,T,j,mem_of_mem_erase l,mem_of_mem_erase r⟩
    exact .inl c
  exact mem_cutEdges.mpr ⟨mem_sdiff.mpr ⟨inside,free⟩,mem_sdiff.mpr ⟨a.rest r,z⟩,j.edges d⟩

/-- A fixed vertex in the guard that can occur in a witness
only with this spare present. It does so on the very next move. -/
theorem Offer.forced_hole (least : P.LeastSupports G r K s b) (bad : MinimalBad G W)
    (g : P.Guard G r K s b A) (sub : W ⊆ A) (few : exits G s b A A < 2) :
    ∃ z ∈ A ∩ P.holes G r K s b, Seen G (o.afterSwap i b) z ∧
      ∀ t, ReflTransGen (P.Move G r K b) s t → Seen G (t b) z → i ∈ t b := by
  obtain ⟨J,dec,T,j,_,it,_⟩ := o.immediate m sel least bad
  obtain ⟨z,k,f,e⟩ := (o.both m sel sink j it).2
  obtain ⟨zf,out⟩ := mem_sdiff.mp f
  have d := (o.move_data m sel).1
  have miss : ¬ G.Adj z o.high := fun h =>
    out (d.all_contacts m (mem_filter.mp zf).1 h.symm).1
  have hole : z ∈ P.holes G r K s b := by
    refine mem_hole_iff.mpr ⟨zf,o.afterSwap i,.single (o.choose_spare m sel o.spare),?_⟩
    have step := d.step_degree m z
    change degIn G (o.afterSwap i b) z + (if G.Adj z o.high then 1 else 0) = _ at step
    rw [ite_eq_right miss,ite_eq_left e.symm] at step
    omega
  exact ⟨z,mem_inter.mpr ⟨o.confined m sel sink g sub few j it k,hole⟩,
    ⟨J,T,j,mem_of_mem_erase k⟩,fun _ p a => by_contra fun no =>
      o.private_unseen m sel sink f e p no a⟩

omit o
include m sel sink

/-- Count distinct spare vertices, allowing arbitrary rows,
different departing highs and different old witnesses. -/
theorem Guard.holes_or_exits (g : P.Guard G r K s b A)
    (least : P.LeastSupports G r K s b)
    (offers : ∀ i ∈ Q, ∃ W ⊆ A, MinimalBad G W ∧ Nonempty (P.Offer G r K s b i W)) :
    2 ≤ exits G s b A A ∨ Q.card ≤ (A ∩ P.holes G r K s b).card := by
  classical
  refine or_iff_not_imp_left.mpr fun no => ?_
  have pick (i) (k : i ∈ Q) :
      ∃ z ∈ A ∩ P.holes G r K s b,
        (∃ t, ReflTransGen (P.Move G r K b) s t ∧ t b ⊆ insert i (s b) ∧ Seen G (t b) z) ∧
        i ∉ s b ∧ ∀ t, ReflTransGen (P.Move G r K b) s t → Seen G (t b) z → i ∈ t b := by
    obtain ⟨W,u,bad,⟨a⟩⟩ := offers i k
    obtain ⟨z,h,x,y⟩ := a.forced_hole m sel sink least bad g u (lt_of_not_ge no)
    refine ⟨z,h,⟨_,.single (a.choose_spare m sel a.spare),?_,x⟩,a.away,y⟩
    simp only [Offer.afterSwap,exchange,↓reduceIte]
    exact insert_subset (mem_insert_self ..) ((erase_subset ..).trans (subset_insert ..))
  choose! f hf using pick
  have inj : Set.InjOn f (↑Q : Set V) := by
    intro i k j l e
    obtain ⟨t,p,sub,a⟩ := (hf i k).2.1
    have h := (hf j l).2.2.2 t p (e ▸ a)
    exact ((mem_insert.mp (sub h)).resolve_right (hf j l).2.2.1).symm
  rw [← card_image_of_injOn inj]
  exact card_le_card (image_subset_iff.mpr fun i k => (hf i k).1)

#print axioms Offer.confined
#print axioms Guard.holes_or_exits
end ThreeEdges.Support.Policy
