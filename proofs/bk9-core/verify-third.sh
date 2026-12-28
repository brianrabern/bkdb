#!/usr/bin/env bash
# Run with "lake env bash verify-third.sh" once Mathlib is available.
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
    TriTour TriNinth TriTransport TriSplit TriGuard TriFirst TriClaim TriPrice TriBalance TriEscape \
    TriGate TriBill TriCut TriTen TriReserve TriSecond; do
  echo "$f"
  lean -DwarningAsError=true -o "$work/$f.olean" "$f.lean"
done

cat > "$work/Audit.lean" <<'LEAN'
import TriSecond
open Reopen.Door.Clear Reopen.Door.Clear.Tri
#print BK9.Crit
#print Tri.Triple
#print Tri.Single
#print Tri.Hole
#print Tri.Slides
#print Tri.Turn
#print Tri.donors
#print Tri.ways
#print Tri.exitsAt
#print Tri.Gate
#print Tri.TourData
#print LowEdge.cost
#print Tri.Quiet
#print Tri.StartAt
#print Tri.guarded
#check Tri.locked
#print axioms Tri.locked
#check Tri.funnel
#print axioms Tri.funnel
#check Tri.TourData.one
#print axioms Tri.TourData.one
#check Tri.SplitAt.bill
#print axioms Tri.SplitAt.bill
#check Tri.fourBill
#print axioms Tri.fourBill
#check Tri.ten
#print axioms Tri.ten
#check Tri.StartAt.apart
#print axioms Tri.StartAt.apart
#check Tri.StartAt.balance
#print axioms Tri.StartAt.balance
#check Tri.second
#print axioms Tri.second
#check Tri.twoRich
#print axioms Tri.twoRich

LEAN
lean -DwarningAsError=true "$work/Audit.lean"

if [[ "${1:-}" == "--replay" ]]; then
  bin="$(lean --print-prefix)/bin"
  "$bin/leanexport" TriSecond -- Reopen.Door.Clear.Tri.locked \
    Reopen.Door.Clear.Tri.funnel \
    Reopen.Door.Clear.Tri.TourData.one \
    Reopen.Door.Clear.Tri.SplitAt.bill \
    Reopen.Door.Clear.Tri.fourBill \
    Reopen.Door.Clear.Tri.ten \
    Reopen.Door.Clear.Tri.StartAt.apart \
    Reopen.Door.Clear.Tri.StartAt.balance \
    Reopen.Door.Clear.Tri.second \
    Reopen.Door.Clear.Tri.twoRich > "$work/theorems.jsonl"
  cat > "$work/nanoda.json" <<'JSON'
{
  "export_file_path": "theorems.jsonl",
  "use_stdin": false,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "num_threads": 2,
  "pp_declars": ["Reopen.Door.Clear.Tri.locked", "Reopen.Door.Clear.Tri.funnel", "Reopen.Door.Clear.Tri.TourData.one", "Reopen.Door.Clear.Tri.SplitAt.bill", "Reopen.Door.Clear.Tri.fourBill", "Reopen.Door.Clear.Tri.ten", "Reopen.Door.Clear.Tri.StartAt.apart", "Reopen.Door.Clear.Tri.StartAt.balance", "Reopen.Door.Clear.Tri.second", "Reopen.Door.Clear.Tri.twoRich"],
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
