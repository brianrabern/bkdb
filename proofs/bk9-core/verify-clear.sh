#!/usr/bin/env bash
# Run with "lake env bash verify-clear.sh" once Mathlib is available.
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work:${LEAN_PATH:?use lake env or set the Mathlib search path}"
lean --version
for f in Fork Layer JointWidth RainbowDoor RainbowSearch RainbowWall RainbowCount \
    Veto VetoCount VetoTrail VetoChange VetoBranch VetoTurn \
    ClearSlide ClearExit ClearCount ClearRepair ClearGraph; do
  echo "$f"
  lean -DwarningAsError=true -o "$work/$f.olean" "$f.lean"
done

cat > "$work/Audit.lean" <<'LEAN'
import ClearGraph
open Reopen.Door.Clear
#print Block
#print Reopen.Simple
#print Reopen.Good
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
  "$bin/leanexport" ClearGraph -- \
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
  "pp_declars": ["Reopen.Door.Clear.independentLowFour", "Reopen.Door.Clear.repair"],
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
