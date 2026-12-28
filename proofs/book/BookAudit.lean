import BookProof

/-! # Check the statement in Mathlib terms and guard the import boundary -/

namespace ThreeEdges
open SimpleGraph

example : BK9.Statement := book 9 (by decide)

/-- The same conclusion for a finite vertex type in any universe,
without supplying a decision procedure or an enumeration. -/
theorem book_finite (k : ℕ) (hk : 9 ≤ k) {V : Type*} [Finite V] (G : SimpleGraph V)
    (degree : ∀ v, (G.neighborSet v).ncard ≤ k) (free : G.CliqueFree k) :
    G.Colorable (k - 1) := by
  classical
  let := Fintype.ofFinite V
  let e := (Finite.equivFin V).symm
  let iso := SimpleGraph.Iso.comap e G
  have bound : ∀ v, (G.comap e).degree v ≤ k := by
    intro v
    have h := degree (iso v)
    rwa [SimpleGraph.ncard_neighborSet, iso.degree_eq] at h
  exact (book k hk _ (G.comap e) bound (free.comap iso.isContained)).of_hom iso.symm.toHom

open Lean in
run_cmd do
  let env ← getEnv
  for n in [`BK9.no_order_minimum, `BK9.borodin_kostochka_nine, `BK9.borodin_kostochka] do
    if env.contains n then
      throwError "Imported the previous proof at {n}"
  if env.contains `ThreeEdges.Support.Policy.Layout then
    throwError "Imported the simultaneous choice of domains"
  if env.contains `ThreeEdges.Board.Together then
    throwError "Imported the comparison of triangle membership"
  if env.contains `ThreeEdges.Can then
    throwError "Imported the path diagram argument"
  if env.contains `ThreeEdges.Support.Policy.boardFixed then
    throwError "Imported the attachment history argument"
  if env.contains `ThreeEdges.Support.Policy.original_strip then
    throwError "Imported the suppression argument"
  for n in [``ThreeEdges.book, ``ThreeEdges.book_finite] do
    for ax in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {n}"

#print axioms book_finite
#check @book_finite

end ThreeEdges
