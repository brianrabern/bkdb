#!/usr/bin/env bash
# Run with "lake env bash verify-mixed.sh" once Mathlib is available.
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
    TriRing TriRingEnds TriRingCost TriRingSum TriTwo TriFourRows TriRowCost TriPairs \
    TriCredit TriPins TriMatched TriSpan TriMasks TriMaskRoom TriEncode TriEdgeRow TriEdgeTurn TriEdgeColor; do
  echo "$f"
  lean -DwarningAsError=true -o "$work/$f.olean" "$f.lean"
done

cat > "$work/Audit.lean" <<'LEAN'
import TriEdgeColor
open Reopen.Door.Clear.Tri
#print Triple
#print Signed.Frame
#print Signed.pieces
#print Signed.near
#print Signed.DensityFour
#print Signed.Tiled
#print Signed.Request
#print Signed.Valid
#print Signed.Mixed
#print Signed.Matched
#print Signed.LongSpan
#print Signed.Masks.Ticket
#print Signed.lowPair
#print Signed.Danger
#check Signed.Trial.distinct
#print axioms Signed.Trial.distinct
#check Signed.Trial.regOfFull
#print axioms Signed.Trial.regOfFull
#check Signed.backedFamily
#print axioms Signed.backedFamily
#check Signed.backedColor
#print axioms Signed.backedColor
#check Signed.leafColor
#print axioms Signed.leafColor
#check Signed.fifteen
#print axioms Signed.fifteen
#check Signed.peelRequests
#print axioms Signed.peelRequests
#check Signed.mixedColor
#print axioms Signed.mixedColor
#check Signed.actualMixed
#print axioms Signed.actualMixed
#check Signed.Choice.sameSide
#print axioms Signed.Choice.sameSide
#check Signed.Choice.lossTwo
#print axioms Signed.Choice.lossTwo
#check Signed.Choice.coincide
#print axioms Signed.Choice.coincide
#check Signed.Choice.save
#print axioms Signed.Choice.save
#check Signed.matchedMixed
#print axioms Signed.matchedMixed
#check Signed.matchedColor
#print axioms Signed.matchedColor
#check Signed.Span.twoHits
#print axioms Signed.Span.twoHits
#check Signed.Trial.doubleOne
#print axioms Signed.Trial.doubleOne
#check Signed.Trial.doubleTwo
#print axioms Signed.Trial.doubleTwo
#check Signed.Span.bill
#print axioms Signed.Span.bill
#check Signed.Span.large
#print axioms Signed.Span.large
#check Signed.Span.whole
#print axioms Signed.Span.whole
#check Signed.longMixed
#print axioms Signed.longMixed
#check Signed.jointColor
#print axioms Signed.jointColor
#check Signed.Masks.cover
#print axioms Signed.Masks.cover
#check Signed.Masks.room2
#print axioms Signed.Masks.room2
#check Signed.Masks.room3
#print axioms Signed.Masks.room3
#check Signed.Masks.Ticket.one
#print axioms Signed.Masks.Ticket.one
#check Signed.Masks.Ticket.two
#print axioms Signed.Masks.Ticket.two
#check Signed.Masks.Ticket.three
#print axioms Signed.Masks.Ticket.three
#check Signed.Board.paint
#print axioms Signed.Board.paint
#check Signed.Board.encode
#print axioms Signed.Board.encode
#check Signed.tightPair
#print axioms Signed.tightPair
#check Signed.Board.record
#print axioms Signed.Board.record
#check Signed.heavyTriangle
#print axioms Signed.heavyTriangle
#check Signed.localFour
#print axioms Signed.localFour
#check Signed.edgeMass
#print axioms Signed.edgeMass
#check Signed.edgeFamily
#print axioms Signed.edgeFamily
#check Signed.edgeColor
#print axioms Signed.edgeColor
#check Signed.lowMatching
#print axioms Signed.lowMatching
LEAN
lean -DwarningAsError=true "$work/Audit.lean"

if [[ "${1:-}" == "--replay" ]]; then
  bin="$(lean --print-prefix)/bin"
  "$bin/leanexport" TriEdgeColor -- Reopen.Door.Clear.Tri.Signed.Trial.distinct \
    Reopen.Door.Clear.Tri.Signed.Trial.regOfFull \
    Reopen.Door.Clear.Tri.Signed.backedFamily \
    Reopen.Door.Clear.Tri.Signed.backedColor \
    Reopen.Door.Clear.Tri.Signed.leafColor \
    Reopen.Door.Clear.Tri.Signed.fifteen \
    Reopen.Door.Clear.Tri.Signed.peelRequests \
    Reopen.Door.Clear.Tri.Signed.mixedColor \
    Reopen.Door.Clear.Tri.Signed.actualMixed \
    Reopen.Door.Clear.Tri.Signed.Choice.sameSide \
    Reopen.Door.Clear.Tri.Signed.Choice.lossTwo \
    Reopen.Door.Clear.Tri.Signed.Choice.coincide \
    Reopen.Door.Clear.Tri.Signed.Choice.save \
    Reopen.Door.Clear.Tri.Signed.matchedMixed \
    Reopen.Door.Clear.Tri.Signed.matchedColor \
    Reopen.Door.Clear.Tri.Signed.Span.twoHits \
    Reopen.Door.Clear.Tri.Signed.Trial.doubleOne \
    Reopen.Door.Clear.Tri.Signed.Trial.doubleTwo \
    Reopen.Door.Clear.Tri.Signed.Span.bill \
    Reopen.Door.Clear.Tri.Signed.Span.large \
    Reopen.Door.Clear.Tri.Signed.Span.whole \
    Reopen.Door.Clear.Tri.Signed.longMixed \
    Reopen.Door.Clear.Tri.Signed.jointColor \
    Reopen.Door.Clear.Tri.Signed.Masks.cover \
    Reopen.Door.Clear.Tri.Signed.Masks.room2 \
    Reopen.Door.Clear.Tri.Signed.Masks.room3 \
    Reopen.Door.Clear.Tri.Signed.Masks.Ticket.one \
    Reopen.Door.Clear.Tri.Signed.Masks.Ticket.two \
    Reopen.Door.Clear.Tri.Signed.Masks.Ticket.three \
    Reopen.Door.Clear.Tri.Signed.Board.paint \
    Reopen.Door.Clear.Tri.Signed.Board.encode \
    Reopen.Door.Clear.Tri.Signed.tightPair \
    Reopen.Door.Clear.Tri.Signed.Board.record \
    Reopen.Door.Clear.Tri.Signed.heavyTriangle \
    Reopen.Door.Clear.Tri.Signed.localFour \
    Reopen.Door.Clear.Tri.Signed.edgeMass \
    Reopen.Door.Clear.Tri.Signed.edgeFamily \
    Reopen.Door.Clear.Tri.Signed.edgeColor \
    Reopen.Door.Clear.Tri.Signed.lowMatching > "$work/theorems.jsonl"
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
    "Reopen.Door.Clear.Tri.Signed.Trial.distinct",
    "Reopen.Door.Clear.Tri.Signed.Trial.regOfFull",
    "Reopen.Door.Clear.Tri.Signed.backedFamily",
    "Reopen.Door.Clear.Tri.Signed.backedColor",
    "Reopen.Door.Clear.Tri.Signed.leafColor",
    "Reopen.Door.Clear.Tri.Signed.fifteen",
    "Reopen.Door.Clear.Tri.Signed.peelRequests",
    "Reopen.Door.Clear.Tri.Signed.mixedColor",
    "Reopen.Door.Clear.Tri.Signed.actualMixed",
    "Reopen.Door.Clear.Tri.Signed.Choice.sameSide",
    "Reopen.Door.Clear.Tri.Signed.Choice.lossTwo",
    "Reopen.Door.Clear.Tri.Signed.Choice.coincide",
    "Reopen.Door.Clear.Tri.Signed.Choice.save",
    "Reopen.Door.Clear.Tri.Signed.matchedMixed",
    "Reopen.Door.Clear.Tri.Signed.matchedColor",
    "Reopen.Door.Clear.Tri.Signed.Span.twoHits",
    "Reopen.Door.Clear.Tri.Signed.Trial.doubleOne",
    "Reopen.Door.Clear.Tri.Signed.Trial.doubleTwo",
    "Reopen.Door.Clear.Tri.Signed.Span.bill",
    "Reopen.Door.Clear.Tri.Signed.Span.large",
    "Reopen.Door.Clear.Tri.Signed.Span.whole",
    "Reopen.Door.Clear.Tri.Signed.longMixed",
    "Reopen.Door.Clear.Tri.Signed.jointColor",
    "Reopen.Door.Clear.Tri.Signed.Masks.cover",
    "Reopen.Door.Clear.Tri.Signed.Masks.room2",
    "Reopen.Door.Clear.Tri.Signed.Masks.room3",
    "Reopen.Door.Clear.Tri.Signed.Masks.Ticket.one",
    "Reopen.Door.Clear.Tri.Signed.Masks.Ticket.two",
    "Reopen.Door.Clear.Tri.Signed.Masks.Ticket.three",
    "Reopen.Door.Clear.Tri.Signed.Board.paint",
    "Reopen.Door.Clear.Tri.Signed.Board.encode",
    "Reopen.Door.Clear.Tri.Signed.tightPair",
    "Reopen.Door.Clear.Tri.Signed.Board.record",
    "Reopen.Door.Clear.Tri.Signed.heavyTriangle",
    "Reopen.Door.Clear.Tri.Signed.localFour",
    "Reopen.Door.Clear.Tri.Signed.edgeMass",
    "Reopen.Door.Clear.Tri.Signed.edgeFamily",
    "Reopen.Door.Clear.Tri.Signed.edgeColor",
    "Reopen.Door.Clear.Tri.Signed.lowMatching"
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
