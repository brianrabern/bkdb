import Slots.Reservations

/-!
# A353 v2, XV §3. From the moving matching to the residual diagram

Edges here are all moving pairs across the family, before any reservation.
Endpoint order is arbitrary. Each incidence uses a distinct eligible
candidate at its node. Different edges may have the same two nodes.
-/

namespace BK9.V3.Slots

open Finset

variable {N C E : Type*} [DecidableEq C]

/-- A moving matching on the pools. Only endpoint values of `candidate`
are inspected. The injectivity hypothesis is local to each node. -/
structure Matching (E : Type*) (pool : N → Finset C) (a : N → ℕ) where
  node : ∀ n, Node (pool n) (a n)
  u : E → N
  v : E → N
  distinct : ∀ e, u e ≠ v e
  candidate : N → E → C
  eligible : ∀ n e, n = u e ∨ n = v e → candidate n e ∈ (node n).eligible
  unique : ∀ n e f, n = u e ∨ n = v e → n = u f ∨ n = v f →
    candidate n e = candidate n f → e = f

namespace Matching

variable {pool : N → Finset C} {a : N → ℕ} (G : Matching E pool a)

def incident (n : N) (e : E) : Prop := n = G.u e ∨ n = G.v e

theorem endpoint_mem (n : N) (e : E) (h : G.incident n e) :
    G.candidate n e ∈ pool n :=
  (mem_sdiff.mp (mem_sdiff.mp (G.eligible n e h)).1).1

variable [Fintype E] [DecidableEq N]

def star (n : N) : Finset E := univ.filter fun e => n = G.u e ∨ n = G.v e

/-- The matching bounds the original degree, including edges later removed. -/
theorem degree_le (n : N) : (G.star n).card ≤ (G.node n).eligible.card := by
  apply card_le_card_of_injOn (G.candidate n)
  · exact fun e he => G.eligible n e (mem_filter.mp he).2
  exact fun e he f hf => G.unique n e f (mem_filter.mp he).2 (mem_filter.mp hf).2

theorem special_unique (n : N) (h : (G.node n).special) (e f : E)
    (he : G.incident n e) (hf : G.incident n f) : e = f :=
  card_le_one.mp ((G.degree_le n).trans ((G.node n).special_count h))
    e (mem_filter.mpr ⟨mem_univ _, he⟩) f (mem_filter.mpr ⟨mem_univ _, hf⟩)

noncomputable def kind (n : N) : Kind := (G.node n).kind (G.star n).card

theorem special_exceptional (n : N) (h : (G.node n).special) : G.kind n = .exceptional :=
  ((G.node n).exceptional_iff _).mpr (Or.inl h)

/-- Remove blocked incidences, special discards and pairs of exceptional nodes. -/
def retained (e : E) : Prop :=
  (∀ n, G.incident n e → G.candidate n e ∉ (G.node n).reserve ∧ ¬ (G.node n).special) ∧
  ¬ (G.kind (G.u e) = .exceptional ∧ G.kind (G.v e) = .exceptional)

noncomputable instance : DecidablePred G.retained := Classical.decPred _

abbrev Residual := {e : E // G.retained e}

/-- Orient the remaining pairs only now. If one endpoint is exceptional it
must be the left one. -/
noncomputable def diagram : Diagram G.Residual N where
  kind := G.kind
  real := fun n => (G.node n).real
  left := fun e => if G.kind (G.v e) = .exceptional then G.v e else G.u e
  right := fun e => if G.kind (G.v e) = .exceptional then G.u e else G.v e
  distinct := by
    intro e
    split
    · exact (G.distinct e).symm
    exact G.distinct e
  oriented := by
    intro e
    split
    · exact fun h => e.property.2 ⟨h, ‹_›⟩
    assumption

theorem incidence (n : N) (e : G.Residual) :
    n = G.diagram.left e ∨ n = G.diagram.right e ↔ G.incident n e := by
  simp only [diagram, incident]
  split
  · exact or_comm
  exact Iff.rfl

theorem residual_le (n : N) : G.diagram.degree n ≤ (G.star n).card := by
  apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
  intro e he
  exact mem_filter.mpr ⟨mem_univ _, (G.incidence n e).mp (mem_filter.mp he).2⟩

/-- All incidences at a special node were removed before applying Hall.
The same holds if the reservation blocks all eligible candidates. -/
theorem removed (n : N) (h : (G.node n).special ∨ (G.node n).covered) :
    G.diagram.degree n = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro e he
  have inc := (G.incidence n e).mp (mem_filter.mp he).2
  obtain ⟨ok, ns⟩ := e.property.1 n inc
  rcases h with special | covered
  · exact ns special
  exact ok ((G.node n).covered_blocks covered (G.eligible n e inc))

/-- No fit inequalities are assumed about the residual diagram. -/
theorem fits : G.diagram.Fits := fun n =>
  (G.node n).fits _ _ (G.degree_le n) (G.residual_le n) (G.removed n)

/-- `m` is the nonexceptional endpoint of the pair and `n` the other.
This condition uses the original, unordered edge data. -/
def against (n m : N) (e : E) : Prop :=
  ((n = G.u e ∧ m = G.v e) ∨ (n = G.v e ∧ m = G.u e)) ∧
    G.kind m ≠ .exceptional

theorem against_incident {n m : N} {e : E} (h : G.against n m e) : G.incident n e := by
  rcases h.1 with ⟨h, _⟩ | ⟨h, _⟩
  · exact Or.inl h
  exact Or.inr h

theorem against_endpoints {n m : N} {e : E} (h : G.against n m e)
    {k : N} (inc : G.incident k e) : k = n ∨ k = m := by
  unfold incident at inc
  rcases h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact inc
  exact inc.symm

theorem against_retained {n m : N} {e : E} (h : G.against n m e)
    (ns : ¬ (G.node n).special)
    (allowed : ∀ k, G.incident k e → G.candidate k e ∉ (G.node k).reserve) :
    G.retained e := by
  refine ⟨fun k inc => ⟨allowed k inc, ?_⟩, ?_⟩
  · rcases G.against_endpoints h inc with rfl | rfl
    · exact ns
    exact fun special => h.2 (G.special_exceptional _ special)
  intro both
  rcases h with ⟨⟨_, rfl⟩ | ⟨_, rfl⟩, hn⟩
  · exact hn both.2
  exact hn both.1

theorem against_discard {n m : N} {e : G.Residual}
    (h : G.against n m e) (discard : G.diagram.mayDiscard e) :
    G.diagram.left e = n ∧ G.diagram.right e = m := by
  have hl := G.against_endpoints h ((G.incidence _ e).mp (Or.inl rfl))
  have hr := G.against_endpoints h ((G.incidence _ e).mp (Or.inr rfl))
  have ne : G.diagram.left e ≠ m := by
    intro eq
    apply h.2
    rw [← eq]
    exact discard.1
  exact ⟨hl.resolve_right ne, hr.resolve_left fun eq =>
    G.diagram.distinct e ((hl.resolve_right ne).trans eq.symm)⟩

end Matching

end BK9.V3.Slots
