#!/usr/bin/env bash
# Run with "lake env bash verify-ring.sh" once Mathlib is available.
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
    TriGate TriBill TriCut TriTen TriReserve TriSecond \
    TriPalette TriLoad TriMenu TriStrip TriSix TriSigned TriTiles TriRoots TriSpacing TriEnds TriClusters \
    TriRing TriRingEnds TriRingCost TriRingSum TriTwo TriFourRows TriRowCost TriPairs; do
  echo "$f"
  lean -DwarningAsError=true -o "$work/$f.olean" "$f.lean"
done

cat > "$work/Audit.lean" <<'LEAN'
import TriPairs
open Reopen.Door.Clear.Tri
#print Triple
#print Signed.Frame
#print Signed.Robust
#print Signed.Tiled
#print Signed.pieces
#print Signed.near
#print Signed.rejects
#print Signed.Span
#print Signed.Possible
#print Signed.Cheap
#print Signed.Sparse
#print Signed.DensityFour
#print Signed.Backed
#check Signed.Trial.notBlock
#print axioms Signed.Trial.notBlock
#check Signed.Trial.rim
#print axioms Signed.Trial.rim
#check Signed.Trial.dichotomy
#print axioms Signed.Trial.dichotomy
#check Signed.Trial.sixBill
#print axioms Signed.Trial.sixBill
#check Signed.Trial.middle
#print axioms Signed.Trial.middle
#check Signed.Trial.maxThree
#print axioms Signed.Trial.maxThree
#check Signed.strictBill
#print axioms Signed.strictBill
#check Signed.budgetNine
#print axioms Signed.budgetNine
#check Signed.lostSix
#print axioms Signed.lostSix
#check Signed.chargeColor
#print axioms Signed.chargeColor
#check Signed.possibleInfo
#print axioms Signed.possibleInfo
#check Signed.twoCheap
#print axioms Signed.twoCheap
#check Signed.twoColor
#print axioms Signed.twoColor
#check Signed.obstruction
#print axioms Signed.obstruction
#check Signed.twoTurns
#print axioms Signed.twoTurns
#check Signed.fourTurns
#print axioms Signed.fourTurns
#check Signed.smallAux
#print axioms Signed.smallAux
#check Signed.oneTriangle
#print axioms Signed.oneTriangle
#check Signed.rowBound
#print axioms Signed.rowBound
#check Signed.sparseAux
#print axioms Signed.sparseAux
#check Signed.fourPerTriangle
#print axioms Signed.fourPerTriangle
#check Signed.backedColor
#print axioms Signed.backedColor
#check Signed.leafHits
#print axioms Signed.leafHits
#check Signed.leafColor
#print axioms Signed.leafColor

LEAN
lean -DwarningAsError=true "$work/Audit.lean"

if [[ "${1:-}" == "--replay" ]]; then
  bin="$(lean --print-prefix)/bin"
  "$bin/leanexport" TriPairs -- Reopen.Door.Clear.Tri.Signed.Trial.notBlock \
    Reopen.Door.Clear.Tri.Signed.Trial.rim \
    Reopen.Door.Clear.Tri.Signed.Trial.dichotomy \
    Reopen.Door.Clear.Tri.Signed.Trial.sixBill \
    Reopen.Door.Clear.Tri.Signed.Trial.middle \
    Reopen.Door.Clear.Tri.Signed.Trial.maxThree \
    Reopen.Door.Clear.Tri.Signed.strictBill \
    Reopen.Door.Clear.Tri.Signed.budgetNine \
    Reopen.Door.Clear.Tri.Signed.lostSix \
    Reopen.Door.Clear.Tri.Signed.chargeColor \
    Reopen.Door.Clear.Tri.Signed.possibleInfo \
    Reopen.Door.Clear.Tri.Signed.twoCheap \
    Reopen.Door.Clear.Tri.Signed.twoColor \
    Reopen.Door.Clear.Tri.Signed.obstruction \
    Reopen.Door.Clear.Tri.Signed.twoTurns \
    Reopen.Door.Clear.Tri.Signed.fourTurns \
    Reopen.Door.Clear.Tri.Signed.smallAux \
    Reopen.Door.Clear.Tri.Signed.oneTriangle \
    Reopen.Door.Clear.Tri.Signed.rowBound \
    Reopen.Door.Clear.Tri.Signed.sparseAux \
    Reopen.Door.Clear.Tri.Signed.fourPerTriangle \
    Reopen.Door.Clear.Tri.Signed.backedColor \
    Reopen.Door.Clear.Tri.Signed.leafHits \
    Reopen.Door.Clear.Tri.Signed.leafColor > "$work/theorems.jsonl"
  cat > "$work/nanoda.json" <<'JSON'
{
  "export_file_path": "theorems.jsonl",
  "use_stdin": false,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "num_threads": 2,
  "pp_declars": [
    "Reopen.Door.Clear.Tri.Signed.Trial.notBlock",
    "Reopen.Door.Clear.Tri.Signed.Trial.rim",
    "Reopen.Door.Clear.Tri.Signed.Trial.dichotomy",
    "Reopen.Door.Clear.Tri.Signed.Trial.sixBill",
    "Reopen.Door.Clear.Tri.Signed.Trial.middle",
    "Reopen.Door.Clear.Tri.Signed.Trial.maxThree",
    "Reopen.Door.Clear.Tri.Signed.strictBill",
    "Reopen.Door.Clear.Tri.Signed.budgetNine",
    "Reopen.Door.Clear.Tri.Signed.lostSix",
    "Reopen.Door.Clear.Tri.Signed.chargeColor",
    "Reopen.Door.Clear.Tri.Signed.possibleInfo",
    "Reopen.Door.Clear.Tri.Signed.twoCheap",
    "Reopen.Door.Clear.Tri.Signed.twoColor",
    "Reopen.Door.Clear.Tri.Signed.obstruction",
    "Reopen.Door.Clear.Tri.Signed.twoTurns",
    "Reopen.Door.Clear.Tri.Signed.fourTurns",
    "Reopen.Door.Clear.Tri.Signed.smallAux",
    "Reopen.Door.Clear.Tri.Signed.oneTriangle",
    "Reopen.Door.Clear.Tri.Signed.rowBound",
    "Reopen.Door.Clear.Tri.Signed.sparseAux",
    "Reopen.Door.Clear.Tri.Signed.fourPerTriangle",
    "Reopen.Door.Clear.Tri.Signed.backedColor",
    "Reopen.Door.Clear.Tri.Signed.leafHits",
    "Reopen.Door.Clear.Tri.Signed.leafColor"
  ],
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
