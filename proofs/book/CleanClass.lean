import SpareHoles

/-! # Recurrent exchanges without new small cores -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t : Sides V} {b : Bool} {K : Holds V}
    {C D A B Q R W T : Finset V} {v w x y z i : V}
    {J : SimpleGraph V} [DecidableRel J.Adj]

variable {u v' : Sides V} {n : ℕ}

/-- Only use offers on live cores and choose replacements that
never create a core with fewer than four intrinsic exits. -/
def Clean (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) (b : Bool) (s t : Sides V) : Prop :=
  P.Move G r K b s t ∧
  (∃ i W, ∃ o : P.Offer G r K s b i W, CoreAt G s b (W ∩ fixed G s b) ∧
    t = o.afterSwap i) ∧
  ∀ A, ¬ CoreAt G s b A → CoreAt G t b A →
    ∃ n, P.Recorded G r K s b A n ∧ 4 ≤ n

theorem clean_path (p : ReflTransGen (P.Clean G r K b) s t) :
    ReflTransGen (P.Move G r K b) s t := by
  induction p with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail h.1

theorem Recorded.before (p : ReflTransGen (P.Move G r K b) s t)
    (a : P.Recorded G r K t b A n) : P.Recorded G r K s b A n := by
  obtain ⟨u,h,k⟩ := a
  exact ⟨u,p.trans h,k⟩

theorem clean_gain (p : ReflTransGen (P.Clean G r K b) s t)
    (off : ¬ CoreAt G s b A) (on : CoreAt G t b A) :
    ∃ n, P.Recorded G r K s b A n ∧ 4 ≤ n := by
  induction p with
  | refl => exact (off on).elim
  | @tail l k h step ih =>
    by_cases live : CoreAt G l b A
    · exact ih live
    obtain ⟨n,a,c⟩ := step.2.2 A live on
    exact ⟨n,a.before (clean_path h),c⟩

/-- A walk removing i has an actual offer departing at i. -/
theorem clean_loss (p : ReflTransGen (P.Clean G r K b) s t)
    (atStart : i ∈ s b) (off : i ∉ t b) :
    ∃ u v, ReflTransGen (P.Clean G r K b) s u ∧ P.Clean G r K b u v ∧
      ∃ j W, ∃ o : P.Offer G r K u b j W, CoreAt G u b (W ∩ fixed G u b) ∧
        v = o.afterSwap j ∧ o.high = i := by
  induction p with
  | refl => exact (off atStart).elim
  | @tail l k h step ih =>
    by_cases here : i ∈ l b
    · obtain ⟨j,W,o,c,eq⟩ := step.2.1
      refine ⟨l,k,h,step,j,W,o,c,eq,?_⟩
      by_contra ne
      exact off (by rw [eq]; simp [Offer.afterSwap,exchange,here,Ne.symm ne])
    exact ih here

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s) (o : P.Offer G r K s b i W)
include m sel sink o

theorem Offer.choose_clean (d : CoreAt G s b (W ∩ fixed G s b)) :
    ∃ j ∈ o.pool, P.Clean G r K b s (o.afterSwap j) := by
  obtain ⟨j,l,h⟩ := o.clean_swap m sel sink rfl
  exact ⟨j,l,o.choose_spare m sel l,⟨j,W,o.sibling j l,d,rfl⟩,
    fun A old a => (h A old a).2.2⟩

/-- Any core authorizing a step inside a terminal clean class
must itself have at least four exits. -/
theorem Offer.recurrent (d : CoreAt G s b (W ∩ fixed G s b))
    (back : ReflTransGen (P.Clean G r K b) (o.afterSwap i) s) :
    ∃ n, P.Recorded G r K s b (W ∩ fixed G s b) n ∧ 4 ≤ n := by
  have step := ReflTransGen.single (o.choose_spare m sel o.spare)
  have off : ¬ CoreAt G (o.afterSwap i) b (W ∩ fixed G s b) :=
    fun live => o.away_when_live m sel sink step rfl live (by simp [Offer.afterSwap,exchange])
  obtain ⟨n,a,c⟩ := clean_gain back off d
  exact ⟨n,a.before step,c⟩

#print axioms clean_gain
#print axioms Offer.recurrent
end ThreeEdges.Support.Policy
