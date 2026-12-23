import FiveArrows

/-! # Ruling out the five given the XIV inputs, XV §5 -/

namespace BK9.V3.ProtectedReduction
open Finset SimpleGraph HighLabels
variable {V : Type*} [DecidableEq V] {J K : SimpleGraph V}
    [DecidableRel J.Adj] [DecidableRel K.Adj]
    {S R : Finset V} {P : Finset (Finset V)} {t : V → Finset V} {m : V → V}
    {x y a : V} (p : ProtectedReduction J S P t m K R)
    (edge : DisplayEdges J S P m)
include p

theorem high_trichotomy (ha : HighAt J S a) :
    a ∈ protectedSet J S P ∨ (∃ y ∈ protectedSet J S P, a = m y) ∨ HighAt K R a := by
  by_cases mark : a ∈ protectedSet J S P
  · exact .inl mark
  right
  by_cases mate : ∃ y ∈ protectedSet J S P, a = m y
  · exact .inl mate
  exact .inr (p.moving_high ha (fun Q hQ aq => mark (mem_protected.mpr ⟨ha,Q,hQ,aq⟩))
    (fun y hy eq => mate ⟨y,hy,eq⟩))

include edge

theorem protected_isolated (hx : x ∈ protectedSet J S P)
    (no : ∀ {y}, y ∈ protectedSet J S P → ¬ Arrow J m x y)
    (none : ∀ a, HighAt K R a → ¬ J.Adj x a) :
    ∀ a, HighAt J S a → ¬ J.Adj x a := by
  intro a ha
  rcases p.high_trichotomy ha with mark | ⟨y,hy,rfl⟩ | high
  · exact edge.protected_apart hx mark
  · exact no hy
  · exact none _ high

theorem exclude_five (lone : LoneHighContact J S P) (small : SmallParents S P)
    (large : 6 ≤ S.card) : R.card ≠ 5 := by
  intro size
  have many : 2 ≤ (protectedSet J S P).card := by
    rw [← p.label_count]
    have := p.size_labels
    by_contra! tiny
    exact small.nine (by omega) (by omega)
  obtain ⟨Q,sub,two⟩ := exists_subset_card_eq many
  obtain ⟨x,y,xy,eq⟩ := card_eq_two.mp two
  subst Q
  have hx := sub (mem_insert_self ..)
  have hy := sub (mem_insert_of_mem (mem_singleton_self ..))
  have cl := p.critical.five_clique size
  have mc : CliqueOn K (protectedSet J S P) :=
    fun _ h _ k e => cl _ (p.marks h) _ (p.marks k) e
  have no := fun {i j} (hi : i ∈ protectedSet J S P) (hj : j ∈ protectedSet J S P) =>
    p.no_arrow_five edge lone size small hi hj
  have link := ((p.mark_link edge mc hx hy xy).resolve_left (no hx hy)).resolve_left (no hy hx)
  have none (v a) (ha : HighAt K R a) : ¬ J.Adj v a := by
    have := cl.degIn_add_one ha.1
    have := ha.2
    omega
  exact edge.isolated hx hy link
    (p.protected_isolated edge hx (no hx) (none x))
    (p.protected_isolated edge hy (no hy) (none y))

end BK9.V3.ProtectedReduction
