import SingleCandidate

/-! # A non-circular justification of the plain test, XV §2 -/

namespace BK9.V3.Slots
open Finset SimpleGraph HighLabels
open scoped Classical
variable {V N A : Type*} [DecidableEq V] {G J K : SimpleGraph V}
    {F : Restriction A N V} {S R T : Finset V} {P : Finset (Finset V)}
    {t : V → Finset V} {m : V → V} {s : A} {n : N} {x h j : V}

/-- Exactly the certificate required for the plain predicate in Displays. -/
def PlainRows (G : SimpleGraph V) (F : Restriction A N V) (n : N) (h : V) :=
  F.family.occupancy n = 2 ∧ ∃ A : Finset V, A.card = 4 ∧
    Disjoint A (F.family.pool n) ∧ ¬ triangular G A ∧
    ∀ s, F.moving s h → A ⊆ contacts G (F.H s) h

variable [DecidableRel G.Adj] [DecidableRel J.Adj] [DecidableRel K.Adj]

theorem CandidatePositions.plain_rows
    (q : CandidatePositions F s J S P) (p : ProtectedReduction J S P t m K R)
    (inc : J ≤ G) (cap : ∀ v ∈ S, degIn G S v ≤ 5)
    (d : LowTriangle K R T h j) (eq : T ∩ protectedSet J S P = {x})
    (edge : J.Adj (m x) h) (hn : h ∈ F.family.pool n) : PlainRows G F n h := by
  obtain ⟨two,external⟩ := q.single_pool p d eq edge hn
  have ne : (T ∩ protectedSet J S P).Nonempty := by rw [eq]; simp
  have takes : ∀ u ∈ T ∩ protectedSet J S P, J.Adj (m u) h := by
    rw [eq]
    exact fun _ hu => (mem_singleton.mp hu).symm ▸ edge
  have rows := p.contact_rows d ne takes inc cap
  simp only [eq,image_singleton,card_singleton] at rows
  refine ⟨two,anchors J S h \ {m x},by omega,Finset.disjoint_left.mpr
    (fun _ hu => external _ hu n),rows.2.2.2,?_⟩
  intro z _ u hu
  obtain ⟨us,e⟩ := mem_anchors.mp (mem_sdiff.mp hu).1
  simp only [contacts,mem_filter]
  exact ⟨(F.fixed_H (external _ hu) s z).mp (q.inside us),inc e⟩

end BK9.V3.Slots
