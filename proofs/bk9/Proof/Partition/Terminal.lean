import Partition.System

/-! # A353 v2 IV §4. A reachable terminal class in a finite system -/

namespace BK9.V3.Partition

open Relation

variable {S : Type*} {step : S → S → Prop}

/-- A root whose reachable class is strongly connected.
Every successor remains in the class by concatenating walks. -/
def Terminal (step : S → S → Prop) (r : S) : Prop :=
  ∀ s, ReflTransGen step r s → ReflTransGen step s r

theorem terminal_exists [Finite S] (step : S → S → Prop) (p : S) :
    ∃ r, ReflTransGen step p r ∧ Terminal step r := by
  classical
  let _ := Fintype.ofFinite S
  let cone (s : S) := Finset.univ.filter (ReflTransGen step s)
  have member (a b : S) : b ∈ cone a ↔ ReflTransGen step a b := by simp [cone]
  obtain ⟨r, hr, minimal⟩ := Finset.exists_min_image (cone p)
    (fun s => (cone s).card) ⟨p, (member _ _).mpr .refl⟩
  have pre := (member _ _).mp hr
  refine ⟨r, pre, ?_⟩
  intro s path
  have sub : cone s ⊆ cone r :=
    fun t ht => (member _ _).mpr (path.trans ((member _ _).mp ht))
  have eq := Finset.eq_of_subset_of_card_le sub
    (minimal s ((member _ _).mpr (pre.trans path)))
  exact (member _ _).mp (eq.symm ▸ (show r ∈ cone r from (member _ _).mpr .refl))

theorem Terminal.returning {r p q : S} (t : Terminal step r)
    (path : ReflTransGen step r p) (next : step p q) :
    ReflTransGen step q p := (t q (path.tail next)).trans path

theorem Terminal.constant {r : S} (t : Terminal step r) {α : Type*} [PartialOrder α]
    (f : S → α) (mono : ∀ p q, ReflTransGen step r p → step p q → f p ≤ f q)
    {p : S} (path : ReflTransGen step r p) : f r = f p := by
  have le (a b : S) (pre : ReflTransGen step r a) (walk : ReflTransGen step a b) : f a ≤ f b := by
    induction walk with
    | refl => exact le_rfl
    | tail rest last ih => exact ih.trans (mono _ _ (pre.trans rest) last)
  exact le_antisymm (le _ _ .refl path) (le _ _ path (t _ path))

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Apply after adding any filled-state rules which preserve the invariant.
The legitimate start is a primary minimum with the fewest holes and no marks. -/
theorem terminal_system (m : Reverse.Minimum G) (extra : Position V → Position V → Prop)
    (keep : ∀ p q, Ready G p → extra p q → Ready G q) :
    let move := fun p q => Preliminary G p q ∨ extra p q
    ∃ p r, Ready G p ∧ First G p.B p.H ∧ p.marks = ∅ ∧
      ReflTransGen move p r ∧ Terminal move r ∧
      ∀ q, ReflTransGen move r q → Ready G q := by
  intro move
  obtain ⟨p, ready, empty, first⟩ := first_ready m
  obtain ⟨r, path, terminal⟩ := terminal_exists move p
  refine ⟨p, r, ready, first, empty, path, terminal, ?_⟩
  have invariant (q : Position V) (walk : ReflTransGen move p q) : Ready G q := by
    induction walk with
    | refl => exact ready
    | tail _ last ih =>
      rcases last with old | new
      · exact old.ready m ih
      exact keep _ _ ih new
  exact fun q h => invariant q (path.trans h)

end BK9.V3.Partition
