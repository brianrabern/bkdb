import BookAudit
import AllDegrees

/-! Compare the two bkdb routes after BookAudit has checked the
standalone proof. This module is never imported by either proof. -/
open Lean

private partial def visit (env : Environment) (n : Name) : StateM NameSet Unit := do
  if (← get).contains n then return
  let some idx := env.getModuleIdxFor? n | return
  let mod := env.header.moduleNames[idx.toNat]!
  -- These libraries have no imports from bkdb.
  if [`Mathlib, `Lean, `Init, `Batteries, `Std, `Aesop, `Qq, `ProofWidgets,
      `Plausible, `ImportGraph, `LeanSearchClient].contains mod.getRoot then return
  modify (·.insert n)
  let some ci := env.find? n | return
  for k in ci.type.getUsedConstants do visit env k
  if let some v := ci.value? (allowOpaque := true) then
    for k in v.getUsedConstants do visit env k

run_cmd do
  let env ← getEnv
  let shared := [``BK9.V3.CriticalOn.density_cut, ``BK9.V3.CriticalOn.density_bound,
    ``BK9.V3.CriticalOn.non_ore_bound, ``BK9.V3.CriticalOn.ore_iff, ``BK9.V3.Partition.cost]
  let first := [``BK9.V3.Partition.joint_exists, ``BK9.V3.Partition.Joint.start_separation,
    ``BK9.V3.Partition.Joint.witness_ore]
  let second := [``ThreeEdges.Holds.avoid, ``ThreeEdges.Support.System.separate,
    ``ThreeEdges.Support.Policy.Layout.Position.complete,
    ``ThreeEdges.separation, ``ThreeEdges.Board.separate,
    ``ThreeEdges.Support.Policy.fixed_triangle,
    ``ThreeEdges.Support.Policy.four_marks, ``ThreeEdges.Census.no_four,
    ``ThreeEdges.Census.all_covered, ``ThreeEdges.Support.Policy.no_ore_minimum]
  for (root, required, excluded) in [(``BK9.borodin_kostochka, first, second),
      (``ThreeEdges.book, second, first)] do
    let (_, seen) := (visit env root).run {}
    for n in shared ++ required do
      unless seen.contains n do throwError "Missing dependency of {root}: {n}"
      logInfo m!"{root} uses {n}"
    for n in excluded do
      if seen.contains n then throwError "Unexpected dependency of {root}: {n}"
    for ax in ← collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom of {root}: {ax}"

#print axioms BK9.V3.CriticalOn.density_cut
#print axioms BK9.borodin_kostochka
#print axioms ThreeEdges.book
