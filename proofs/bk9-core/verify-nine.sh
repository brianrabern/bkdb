#!/usr/bin/env bash
# Run with "lake env bash verify-nine.sh" once Mathlib is available.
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
    TriPeel TriForce TriExtend TriDouble TriBlank TriFork TriLift TriCore \
    TriTour TriNinth TriTransport TriSplit TriGuard TriFirst TriClaim TriPrice TriBalance TriEscape; do
  echo "$f"
  lean -DwarningAsError=true -o "$work/$f.olean" "$f.lean"
done

cat > "$work/Audit.lean" <<'LEAN'
import TriEscape
open Reopen.Door.Clear Reopen.Door.Clear.Tri
#print BK9.Crit
#print Tri.Cap
#print Tri.Triple
#print Tri.Single
#print Tri.Hole
#print Tri.Once
#print Tri.Turn
#print Tri.ports
#print Tri.donors
#print Tri.ways
#print Tri.sparePair
#print Tri.Thin
#print Tri.Slides
#print Tri.Wall
#print Tri.Touch
#check Tri.Turn.good
#print axioms Tri.Turn.good
#check Tri.budget
#print axioms Tri.budget
#check Tri.forkCount
#print axioms Tri.forkCount
#check Tri.sharp
#print axioms Tri.sharp
#check Tri.Thin.few
#print axioms Tri.Thin.few
#check Tri.ninth
#print axioms Tri.ninth
#check Tri.depart
#print axioms Tri.depart
#check Tri.thirdExit
#print axioms Tri.thirdExit
#check Tri.Twins.follows
#print axioms Tri.Twins.follows
#check Tri.Twins.lowPath
#print axioms Tri.Twins.lowPath
#check Tri.Thin.singleOrAll
#print axioms Tri.Thin.singleOrAll
#check Tri.Thin.split
#print axioms Tri.Thin.split
#check Tri.Mark.protect
#print axioms Tri.Mark.protect
#check Tri.Entry.seven
#print axioms Tri.Entry.seven
#check Tri.Entry.eight
#print axioms Tri.Entry.eight
#check Tri.upper
#print axioms Tri.upper
#check Tri.Search.impossible
#print axioms Tri.Search.impossible
#check Tri.enter
#print axioms Tri.enter
#check Tri.allThin
#print axioms Tri.allThin
#check Tri.escape
#print axioms Tri.escape
#check Tri.threeNew
#print axioms Tri.threeNew

LEAN
lean -DwarningAsError=true "$work/Audit.lean"

if [[ "${1:-}" == "--replay" ]]; then
  bin="$(lean --print-prefix)/bin"
  "$bin/leanexport" TriEscape -- \
    Reopen.Door.Clear.Tri.escape \
    Reopen.Door.Clear.Tri.threeNew \
    Reopen.Door.Clear.Tri.sharp \
    Reopen.Door.Clear.Tri.ninth \
    Reopen.Door.Clear.Tri.Thin.split \
    Reopen.Door.Clear.Tri.Twins.follows \
    Reopen.Door.Clear.Tri.thirdExit \
    Reopen.Door.Clear.Tri.depart > "$work/theorems.jsonl"
  cat > "$work/nanoda.json" <<'JSON'
{
  "export_file_path": "theorems.jsonl",
  "use_stdin": false,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "num_threads": 2,
  "pp_declars": ["Reopen.Door.Clear.Tri.escape", "Reopen.Door.Clear.Tri.threeNew", "Reopen.Door.Clear.Tri.sharp", "Reopen.Door.Clear.Tri.ninth", "Reopen.Door.Clear.Tri.Thin.split", "Reopen.Door.Clear.Tri.Twins.follows", "Reopen.Door.Clear.Tri.thirdExit", "Reopen.Door.Clear.Tri.depart"],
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
