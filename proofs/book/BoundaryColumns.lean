import BoundarySpread

/-! # Read each old colour in a trial which leaves it alone -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S L P Q R : Finset V} {x y z : V}
local notation "Hh" => hi G S
local notation "Ll" => lo G S

variable {A B U : Finset V} {v : V} {w : V → ℤ}
    {M N : V → Finset ℕ} {a b : ℕ}

variable {T : Finset V} {c f : V → ℕ} {L : V → V → Finset ℕ} {pick : ℕ → V}

noncomputable def old (a : ℕ) (pick : ℕ → V) (L : V → V → Finset ℕ) (v : V) :=
  ((range 4).erase a).filter fun b => b ∈ L (pick b) v

structure Trials (G : SimpleGraph V) [DecidableRel G.Adj] (U T : Finset V)
    (c : V → ℕ) (a : ℕ) (pick : ℕ → V) (L : V → V → Finset ℕ) : Prop where
  size : 3 ≤ T.card
  inj : Set.InjOn c ↑T
  sel : ∀ b, pick b ∈ T
  bad : ∀ i ∈ T, Bad G U (L i)
  thin : ∀ i ∈ T, ∀ b ≠ a, (deltaAt U (L i) (L (pick b)) b).card ≤ 2
  same : ∀ i ∈ T, ∀ b ≠ a, c i ≠ b → (deltaAt U (L i) (L (pick b)) b).card = 0

noncomputable def sideLists (G : SimpleGraph V) (A : Finset V) (v : V) (L : V → V → Finset ℕ) :=
  fun i => restrictAt G A (L i) v

theorem Trials.side (t : Trials G U T c a pick L) (p : SplitAt G U A B v) (cn : ConnOn G U) :
    Trials G A T c a pick (sideLists G A v L) := by
  refine ⟨t.size,t.inj,t.sel,fun i h => (t.bad i h).side p cn,?_,?_⟩
  · exact fun i h b n => (thin_side p cn (t.bad i h) (t.bad _ (t.sel b))).trans (t.thin i h b n)
  exact fun i h b n e => Nat.eq_zero_of_le_zero
    ((thin_side p cn (t.bad i h) (t.bad _ (t.sel b))).trans (t.same i h b n e).le)

theorem Trials.split (t : Trials G U T c a pick L) (p : SplitAt G U A B v) (cn : ConnOn G U) :
    (old a pick (sideLists G A v L) v).card + (old a pick (sideLists G B v L) v).card =
    (old a pick L v).card := by
  have d : Disjoint (old a pick (sideLists G A v L) v) (old a pick (sideLists G B v L) v) := by
    apply Finset.disjoint_left.mpr
    intro b i j
    exact (split_one p cn (t.bad _ (t.sel b)) b).mp (mem_filter.mp i).2 |>.2 (mem_filter.mp j).2
  rw [← card_union_of_disjoint d]
  congr 1
  ext b
  simp only [old,mem_union,mem_filter,sideLists,restrictAt,update_self,
    ← partition p (t.bad _ (t.sel b)).2,mem_union]
  tauto

def FitsOld (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (a : ℕ) (pick : ℕ → V)
    (L : V → V → Finset ℕ) (f : V → ℕ) (x : V) :=
  if f x = a then (old a pick L x).card < degIn G U x else f x ∈ old a pick L x

theorem fit_away (p : SplitAt G U A B v) (i : x ∈ A) (n : x ≠ v)
    (h : FitsOld G U a pick L f x) : FitsOld G A a pick (sideLists G A v L) f x := by
  simpa only [FitsOld,old,sideLists,restrictAt,update_of_ne n,away p i n] using h

end ThreeEdges.Boundary
