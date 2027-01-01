import RowCycle

/-! # What a numerical bound would have to exclude -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t : Sides V} {b : Bool} {K : Holds V}
    {C D A B Q R W T : Finset V} {v w x y z i : V}
    {J : SimpleGraph V} [DecidableRel J.Adj]

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s)
include m sel sink

/-- At one omitted name the corrected cost is at least eight.
If all names are present, every arc excludes a present name. -/
theorem cycle_cost (h : Q.Nonempty)
    (step : ∀ x ∈ Q, ∃ y ∈ Q, ∃ D, P.ArcCore G r K s b x y D)
    (p : ReflTransGen (P.Move G r K b) s t) :
    ∃ D n, P.InCatalogue G r K s b D ∧ P.Recorded G r K s b D n ∧ 4 ≤ n ∧
      1 ≤ (D ∩ P.holes G r K t b).card ∧
      (¬ Q ⊆ t b → 2 ≤ (D ∩ P.holes G r K t b).card) := by
  by_cases all : Q ⊆ t b
  · obtain ⟨x,k⟩ := h
    obtain ⟨y,l,D,a⟩ := step x k
    obtain ⟨n,recD,big⟩ := a.2.2.1
    have meet : ¬ Disjoint D (P.holes G r K t b) := fun clear =>
      a.2.2.2.2.1 t p ((catalogue_iff m sel sink p a.2.1).mpr clear) (all l)
    exact ⟨D,n,a.2.1,recD,big,card_pos.mpr (not_disjoint_iff_nonempty_inter.mp meet),
      fun no => (no all).elim⟩
  obtain ⟨x,k,no⟩ := not_subset.mp all
  obtain ⟨y,_,D,a⟩ := step x k
  obtain ⟨n,recD,big⟩ := a.2.2.1
  obtain ⟨Z,sub,size,force⟩ := a.2.2.2.1
  have two := size.trans (card_le_card (subset_inter sub (force t p no)))
  exact ⟨D,n,a.2.1,recD,big,by omega,fun _ => two⟩

/-- Each step that creates a core inside a terminal clean class
gives an overlapping pair with opposite requirements. -/
theorem clean_pair (p : ReflTransGen (P.Move G r K b) s t)
    (term : Sink (P.Clean G r K b) t) {u v' : Sides V}
    (path : ReflTransGen (P.Clean G r K b) t u)
    (step : P.Clean G r K b u v') (old : ¬ CoreAt G u b A) (a : CoreAt G v' b A) :
    ∃ D i n k, P.InCatalogue G r K s b D ∧ P.InCatalogue G r K s b A ∧
      P.Recorded G r K s b D n ∧ P.Recorded G r K s b A k ∧ 4 ≤ n ∧ 4 ≤ k ∧
      ¬ Disjoint D A ∧ P.Opposed G r K s b D A i := by
  have pu := p.trans (clean_path path)
  have su := sink_again sink pu
  obtain ⟨k,e,ke⟩ := step.2.2 A old a
  obtain ⟨i,W,o,d,eq⟩ := step.2.1
  subst v'
  obtain ⟨n,f,ne⟩ := o.recurrent m sel su d ((term _ (path.tail step)).trans path)
  obtain ⟨meet,opp,_⟩ := o.revival m sel su rfl old a
  exact ⟨_,i,n,k,⟨u,pu,d⟩,⟨_,pu.tail step.1,a⟩,f.before pu,e.before pu,ne,ke,meet,
    fun _ q => opp _ ((sink _ pu).trans q)⟩

/-- A different position for each pair suffices. Disjoint pairs
and all cores with fewer than four exits can be ignored. -/
theorem colour_by_pairs
    (supply : ∀ t, ReflTransGen (P.Move G r K b) s t → ¬ ColOn G (t b) 4 →
      ∃ i W, Nonempty (P.Offer G r K t b i W) ∧ CoreAt G t b (W ∩ fixed G t b))
    (pairs : ∀ D A n k, P.InCatalogue G r K s b D → P.InCatalogue G r K s b A →
      P.Recorded G r K s b D n → P.Recorded G r K s b A k → 4 ≤ n → 4 ≤ k →
      ¬ Disjoint D A →
      ∃ t, ReflTransGen (P.Move G r K b) s t ∧ CoreAt G t b D ∧ CoreAt G t b A) :
    ∃ t, ReflTransGen (P.Move G r K b) s t ∧ ColOn G (t b) 4 := by
  obtain ⟨t,h,term⟩ := terminal_exists (P.Clean G r K b) s
  have p := clean_path h
  refine ⟨t,p,?_⟩
  by_contra no
  obtain ⟨i,W,⟨o⟩,d⟩ := supply t p no
  have st := sink_again sink p
  obtain ⟨j,l,step⟩ := o.choose_clean m sel st d
  have away : ¬ CoreAt G (o.afterSwap j) b (W ∩ fixed G t b) :=
    fun c => (o.sibling j l).away_when_live m sel st (.single step.1) rfl c
      (by simp [Offer.afterSwap,exchange])
  have keep (v) (path : ReflTransGen (P.Clean G r K b) (o.afterSwap j) v) :
      ¬ CoreAt G v b (W ∩ fixed G t b) := by
    induction path with
    | refl => exact away
    | @tail u w q e ih =>
      intro a
      obtain ⟨D,y,n,k,dc,ac,g,f,big,large,meet,opp⟩ := clean_pair m sel sink p term
        ((ReflTransGen.single step).trans q) e ih a
      obtain ⟨v,r,x,z⟩ := pairs _ _ n k dc ac g f big large meet
      exact (opp v r).1 x ((opp v r).2 z)
  exact keep t (term _ (.single step)) d

/-- Only cores blocked at the reference are bounded. Live cores
may have arbitrarily many exits, and the number of holes is irrelevant. -/
theorem colour_by_blocked
    (supply : ∀ t, ReflTransGen (P.Move G r K b) s t →
      (∀ D, CoreAt G t b D → CoreAt G s b D) →
      ¬ ColOn G (t b) 4 → ∃ i W, Nonempty (P.Offer G r K t b i W) ∧
        CoreAt G t b (W ∩ fixed G t b))
    (blocked : ∀ D n, P.InCatalogue G r K s b D → P.Recorded G r K s b D n →
      ¬ CoreAt G s b D → n ≤ 3) :
    ∃ t, ReflTransGen (P.Move G r K b) s t ∧ ColOn G (t b) 4 := by
  classical
  let live (u : Sides V) := univ.filter (CoreAt G u b)
  let L := univ.filter fun u => ReflTransGen (P.Move G r K b) s u ∧
    ∀ A, CoreAt G u b A → CoreAt G s b A
  obtain ⟨t,k,low⟩ := exists_min_image L (fun t => (live t).card)
    ⟨s,mem_filter.mpr ⟨mem_univ _,.refl,fun _ a => a⟩⟩
  obtain ⟨p,only⟩ := (mem_filter.mp k).2
  refine ⟨t,p,?_⟩
  by_contra no
  obtain ⟨i,W,⟨o⟩,d⟩ := supply t p only no
  have cur := sink_again sink p
  obtain ⟨j,l,safe⟩ := o.clean_swap m sel cur rfl
  have path := p.tail (o.choose_spare m sel l)
  have keep (A) (a : CoreAt G (o.afterSwap j) b A) : CoreAt G t b A := by
    by_contra old
    obtain ⟨_,opp,n,recA,big⟩ := safe A old a
    have back := opp s (sink _ p)
    have miss : ¬ CoreAt G s b A := fun c => back.1 (only _ d) (back.2 c)
    have := blocked A n ⟨_,path,a⟩ (recA.before p) miss
    omega
  have lt : live (o.afterSwap j) ⊂ live t := by
    refine ⟨fun A h => mem_filter.mpr ⟨mem_univ _,keep A (mem_filter.mp h).2⟩,fun sub => ?_⟩
    have after := (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ _,d⟩))).2
    exact (o.sibling j l).away_when_live m sel cur (.single (o.choose_spare m sel l)) rfl
      after (by simp [Offer.afterSwap,exchange])
  exact (card_lt_card lt).not_ge (low _ (mem_filter.mpr ⟨mem_univ _,path,fun A h => only A (keep A h)⟩))

#print axioms cycle_cost
#print axioms colour_by_pairs
#print axioms colour_by_blocked
end ThreeEdges.Support.Policy
