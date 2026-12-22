import Slots.Matching

/-!
# A353 v2 XV §§2–3. One assignment on the original moving matching

The conclusions apply to all witnesses in one state when `Family.high`
records high occurrences anywhere in that state. The edge tests refer to
the original matching, including the special discards.
-/

namespace BK9.V3.Slots.Matching

open Finset

variable {S N E C : Type*} [DecidableEq C] [DecidableEq N] [Fintype E] [Fintype N]

/-- Both candidates of an original edge occur as highs in the chosen state. -/
def survives {pool : N → Finset C} {a : N → ℕ} (G : Matching E pool a)
    (F : Family S N C) (s : S) (e : E) : Prop :=
  ∀ n, G.incident n e → F.high s n (G.candidate n e)

variable (F : Family S N C) (G : Matching E F.pool F.occupancy)

/-- The common minimum and the consequences for the original, unfiltered
edges. Against a nonexceptional node, a surviving edge needs an exceptional
node which either has a special rule or faces a half-paying node. -/
structure Solution (blocked : N → Finset C) (s : S) : Prop where
  keep : ∀ n, (G.node n).reserve ⊆ blocked n
  within : ∀ n, blocked n ⊆ F.pool n
  budget : ∀ n, (blocked n).card ≤ (F.pool n).card - F.occupancy n
  minimum : ∀ t, F.score blocked s ≤ F.score blocked t
  safe : ∀ n x, F.high s n x → x ∉ blocked n
  discard : ∀ n m e, G.against n m e → G.survives F s e →
    G.kind n = .exceptional ∧ ((G.node n).special ∨ G.kind m = .half)
  at_most_one : ∀ n m k e f, G.against n m e → G.against n k f →
    G.survives F s e → G.survives F s f → e = f

/-- Apply the single Hall assignment after the reservation, then transfer
its restrictions to every original edge. No hypothesis on the residual
degree, budget, orientation, or number of special discards is needed. -/
theorem realize [Fintype S] [Nonempty S] :
    ∃ blocked s, Solution F G blocked s := by
  let candidate (n : N) (e : G.Residual) := G.candidate n e
  obtain ⟨blocked, keep, within, bound, s, minimum, safe, discard, one⟩ :=
    G.diagram.common_minimum F G.fits (fun n => (G.node n).reserve) candidate
      (fun n => (G.node n).reserve_sub)
      (fun n e h => G.endpoint_mem n e ((G.incidence n e).mp h))
      (fun n => (G.node n).budget.le)
  have lift (e : G.Residual) (high : G.survives F s e) :
      G.diagram.bothHigh F candidate s e :=
    ⟨high _ ((G.incidence _ e).mp (Or.inl rfl)),
     high _ ((G.incidence _ e).mp (Or.inr rfl))⟩
  have residual {n m : N} {e : E} (edge : G.against n m e)
      (high : G.survives F s e) (ns : ¬ (G.node n).special) : G.retained e :=
    G.against_retained edge ns (fun k inc h => safe k _ (high k inc) (keep k h))
  refine ⟨blocked, s, keep, within, fun n => (bound n).trans (G.node n).budget.le,
    minimum, safe, ?_, ?_⟩
  · intro n m e edge high
    by_cases hs : (G.node n).special
    · exact ⟨G.special_exceptional n hs, Or.inl hs⟩
    let r : G.Residual := ⟨e, residual edge high hs⟩
    have pay := discard r (lift r high)
    obtain ⟨hl, hr⟩ := G.against_discard (e := r) edge pay
    rw [← hl, ← hr]
    exact ⟨pay.1, Or.inr pay.2⟩
  intro n m k e f edge edge' high high'
  by_cases hs : (G.node n).special
  · exact G.special_unique n hs e f (G.against_incident edge) (G.against_incident edge')
  let r : G.Residual := ⟨e, residual edge high hs⟩
  let t : G.Residual := ⟨f, residual edge' high' hs⟩
  have hr := lift r high
  have ht := lift t high'
  have lhs := (G.against_discard edge (discard r hr)).1
  have rhs := (G.against_discard edge' (discard t ht)).1
  exact congrArg Subtype.val (one r t hr ht (lhs.trans rhs.symm))

namespace Solution

variable {F G} {blocked : N → Finset C} {s : S} (sol : Solution F G blocked s)

include sol

theorem unreserved (n : N) (x : C) (h : F.high s n x) :
    x ∉ (G.node n).reserve :=
  fun hr => sol.safe n x h (sol.keep n hr)

/-- A plain and a red high cannot occupy a node with two candidates on H. -/
theorem no_single (n : N) (ha : F.occupancy n = 2) {x y : C}
    (plain : x ∈ (G.node n).plain) (red : y ∈ (G.node n).red)
    (hx : F.high s n x) (hy : F.high s n y) : False :=
  ((G.node n).single_blocks ha plain red).elim (sol.unreserved n x hx) (sol.unreserved n y hy)

/-- The empty high and two distinct strong reds cannot coexist at a full seven. -/
theorem no_double (n : N) (ha : F.occupancy n = 3) {x y z : C}
    (empty : x ∈ (G.node n).empty) (sy : y ∈ (G.node n).strong)
    (sz : z ∈ (G.node n).strong) (ne : y ≠ z)
    (hx : F.high s n x) (hy : F.high s n y) (hz : F.high s n z) : False :=
  ((G.node n).double_blocks ha empty sy sz ne).elim (sol.unreserved n x hx)
    (fun h => h.elim (sol.unreserved n y hy) (sol.unreserved n z hz))

theorem mandatory (n m : N) (e : E) (edge : G.against n m e)
    (rule : G.kind n ≠ .exceptional ∨ (¬ (G.node n).special ∧ G.kind m = .sevenOne)) :
    ¬ G.survives F s e := by
  intro high
  obtain ⟨exc, drop⟩ := sol.discard n m e edge high
  rcases rule with hn | ⟨ns, seven⟩
  · exact hn exc
  have h := drop.resolve_left ns
  rw [seven] at h
  contradiction

end Solution

end BK9.V3.Slots.Matching
