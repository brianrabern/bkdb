#!/usr/bin/env bash
# Run with "lake env bash verify-low.sh" once Mathlib is available.
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work:${LEAN_PATH:?use lake env or set the Mathlib search path}"
lean --version
mkdir -p "$work/BK9"
for f in Basic Critical Descent Interfaces GallaiForest; do
  echo "BK9.$f"
  lean -R Proof -o "$work/BK9/$f.olean" "Proof/BK9/$f.lean"
done
for f in Fork Layer JointWidth RainbowDoor RainbowSearch RainbowWall RainbowCount \
    Veto VetoCount VetoTrail VetoChange VetoBranch VetoTurn \
    ClearSlide ClearExit ClearCount ClearRepair ClearGraph \
    LowSlide LowMark LowExit LowCompare LowLeaf LowCount LowBoundary LowShape LowGraph; do
  echo "$f"
  lean -DwarningAsError=true -o "$work/$f.olean" "$f.lean"
done

cat > "$work/Audit.lean" <<'LEAN'
import LowGraph
open Reopen.Door.Clear
#print BK9.Crit
#print BK9.ColOn
#print BK9.CliqueOn
#print Block
#print Reopen.Simple
#print Reopen.Good
#check LowEdge.fourColor
#print axioms LowEdge.fourColor
#check LowEdge.fourCliqueCase
#check LowEdge.colorable
#print axioms LowEdge.Pair.keep
#print axioms LowEdge.separate
#print axioms LowEdge.commonVeto
#print axioms LowEdge.noLeaf
#print axioms LowEdge.full
#print axioms LowEdge.colorable
#print axioms LowEdge.shape
#print axioms LowEdge.fourCliqueCase
#check independentLowFour
#check colorable
#check complete
#check repair
#print axioms staysFree
#print axioms Run.protect
#print axioms price
#print axioms takeExit
#print axioms cost
#print axioms supply
#print axioms augment
#print axioms complete
#print axioms colorable
#print axioms repair
#print axioms independentLowFour
LEAN
lean -DwarningAsError=true "$work/Audit.lean"

if [[ "${1:-}" == "--replay" ]]; then
  bin="$(lean --print-prefix)/bin"
  "$bin/leanexport" LowGraph -- \
    Reopen.Door.Clear.LowEdge.fourColor Reopen.Door.Clear.LowEdge.fourCliqueCase Reopen.Door.Clear.LowEdge.colorable \
    Reopen.Door.Clear.independentLowFour Reopen.Door.Clear.colorable \
    Reopen.Door.Clear.complete Reopen.Door.Clear.repair > "$work/theorems.jsonl"
  cat > "$work/nanoda.json" <<'JSON'
{
  "export_file_path": "theorems.jsonl",
  "use_stdin": false,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "num_threads": 2,
  "pp_declars": ["Reopen.Door.Clear.LowEdge.fourColor", "Reopen.Door.Clear.LowEdge.fourCliqueCase", "Reopen.Door.Clear.independentLowFour", "Reopen.Door.Clear.repair"],
  "pp_to_stdout": true,
  "pp_options": {"proofs": false, "width": 100},
  "print_success_message": true
}
JSON
  cd "$work"
  "$bin/leanchecker" --from-export theorems.jsonl
  "$bin/lean4lean" --import theorems.jsonl
  "$bin/nanoda_bin" nanoda.json
  echo "All three proof replays passed."
fi
