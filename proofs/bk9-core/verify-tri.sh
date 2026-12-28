#!/usr/bin/env bash
# Run with "lake env bash verify-tri.sh" once Mathlib is available.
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
    LowSlide LowMark LowExit LowCompare LowLeaf LowCount LowBoundary LowShape LowGraph \
    TriPeel TriForce TriExtend TriDouble TriBlank TriFork TriLift TriCore; do
  echo "$f"
  lean -DwarningAsError=true -o "$work/$f.olean" "$f.lean"
done

cat > "$work/Audit.lean" <<'LEAN'
import TriCore
open Reopen.Door.Clear Reopen.Door.Clear.Tri
#print BK9.Crit
#print BK9.CliqueOn
#print Block
#print Cap
#print Triple
#print Common
#print Double
#print Clean
#print Group
#print Marked
#print Single
#print Hole
#print Once
#print Passage
#print ExitTo
#print Wall
#check Tri.reduce
#print axioms Tri.reduce
#check Tri.forced
#print axioms Tri.forced
#check Tri.strip
#print axioms Tri.strip
#check Tri.triangleReduction
#print axioms Tri.triangleReduction
#check Tri.mixedColor
#print axioms Tri.mixedColor
#check Tri.jam
#print axioms Tri.jam
#check Tri.passageOrWall
#print axioms Tri.passageOrWall
#check Tri.Wall.stops
#print axioms Tri.Wall.stops
#check Tri.passage_iff
#print axioms Tri.passage_iff
#check Tri.Passage.exists_exit
#print axioms Tri.Passage.exists_exit
#check Tri.ExitTo.run
#print axioms Tri.ExitTo.run
#check Tri.avoid
#print axioms Tri.avoid
#check Tri.twoExits
#print axioms Tri.twoExits
#check Tri.promote
#print axioms Tri.promote
#check Tri.cleanColor
#print axioms Tri.cleanColor
#check Tri.critical
#print axioms Tri.critical
#check Tri.coreReduction
#print axioms Tri.coreReduction

LEAN
lean -DwarningAsError=true "$work/Audit.lean"

if [[ "${1:-}" == "--replay" ]]; then
  bin="$(lean --print-prefix)/bin"
  "$bin/leanexport" TriCore -- \
    Reopen.Door.Clear.Tri.critical \
    Reopen.Door.Clear.Tri.cleanColor \
    Reopen.Door.Clear.Tri.coreReduction \
    Reopen.Door.Clear.Tri.mixedColor \
    Reopen.Door.Clear.Tri.promote \
    Reopen.Door.Clear.Tri.passage_iff \
    Reopen.Door.Clear.Tri.Passage.exists_exit \
    Reopen.Door.Clear.Tri.ExitTo.run \
    Reopen.Door.Clear.Tri.twoExits \
    Reopen.Door.Clear.Tri.avoid > "$work/theorems.jsonl"
  cat > "$work/nanoda.json" <<'JSON'
{
  "export_file_path": "theorems.jsonl",
  "use_stdin": false,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "num_threads": 2,
  "pp_declars": ["Reopen.Door.Clear.Tri.critical", "Reopen.Door.Clear.Tri.cleanColor", "Reopen.Door.Clear.Tri.coreReduction", "Reopen.Door.Clear.Tri.mixedColor", "Reopen.Door.Clear.Tri.promote", "Reopen.Door.Clear.Tri.passage_iff", "Reopen.Door.Clear.Tri.Passage.exists_exit", "Reopen.Door.Clear.Tri.ExitTo.run", "Reopen.Door.Clear.Tri.twoExits", "Reopen.Door.Clear.Tri.avoid"],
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
