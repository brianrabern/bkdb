#!/usr/bin/env bash
# Run with "lake env bash verify-pair.sh" once Mathlib is available.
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
    TriRing TriRingEnds TriRingCost TriRingSum PairClosure PairSpan PairCount PairGraph; do
  echo "$f"
  lean -DwarningAsError=true -o "$work/$f.olean" "$f.lean"
done

cat > "$work/Audit.lean" <<'LEAN'
import PairGraph
import PairSpan
open Reopen.Door.Clear.Tri.Signed.Binary
#print Live
#print Trace
#check pairwise
#check protect
#check forcedAgreement
#print axioms four
#print axioms exactGuard
#print axioms forcedAgreement
#check projected
#check afterDeletion
#print axioms pairwise
#print axioms protect
#check simultaneous
#check smallMove
#print axioms simultaneous
#print axioms smallMove
#print axioms switches
#print axioms projected
#print axioms afterDeletion
LEAN
lean -DwarningAsError=true "$work/Audit.lean"
