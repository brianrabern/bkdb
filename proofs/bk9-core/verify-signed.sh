#!/usr/bin/env bash
# Run with "lake env bash verify-signed.sh" once Mathlib is available.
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
    TriPalette TriLoad TriMenu TriStrip TriSix TriSigned TriTiles TriRoots TriSpacing TriEnds TriClusters; do
  echo "$f"
  lean -DwarningAsError=true -o "$work/$f.olean" "$f.lean"
done

cat > "$work/Audit.lean" <<'LEAN'
import TriClusters
open Reopen.Door.Clear.Tri
#print Triple
#print Signed.Balanced
#print Signed.Forest
#print Signed.PairAt
#print Signed.Paid
#print Signed.NoDiamond
#print Signed.Spaced
#print Signed.Tiled
#print Signed.survives
#print Signed.pieces
#print Signed.load
#print Signed.tariff
#print Signed.Removable
#print Signed.zeros
#check Signed.exactSplit
#print axioms Signed.exactSplit
#check Signed.conservation
#print axioms Signed.conservation
#check Signed.forced
#print axioms Signed.forced
#check Signed.signedColor
#print axioms Signed.signedColor
#check Signed.menuColor
#print axioms Signed.menuColor
#check Signed.feeBound
#print axioms Signed.feeBound
#check Signed.permutationTest
#print axioms Signed.permutationTest
#check Signed.twoPieces
#print axioms Signed.twoPieces
#check Signed.weightOfBlocks
#print axioms Signed.weightOfBlocks
#check Signed.tiles
#print axioms Signed.tiles
#check Signed.survivesOfFailure
#print axioms Signed.survivesOfFailure
#check Signed.fourth
#print axioms Signed.fourth
#check Signed.noTiles
#print axioms Signed.noTiles
#check Signed.tiledTest
#print axioms Signed.tiledTest
#check Signed.rootColor
#print axioms Signed.rootColor
#check Signed.roots
#print axioms Signed.roots
#check Signed.spacedBrooks
#print axioms Signed.spacedBrooks
#check Signed.sharedRoots
#print axioms Signed.sharedRoots
#check Signed.twoLeaves
#print axioms Signed.twoLeaves
#check Signed.boundary
#print axioms Signed.boundary
#check Signed.clusterRoots
#print axioms Signed.clusterRoots
#check Signed.mixedRoots
#print axioms Signed.mixedRoots
#check Signed.extendBoundary
#print axioms Signed.extendBoundary
#check Signed.align
#print axioms Signed.align
#check Signed.forestRoots
#print axioms Signed.forestRoots

LEAN
lean -DwarningAsError=true "$work/Audit.lean"

if [[ "${1:-}" == "--replay" ]]; then
  bin="$(lean --print-prefix)/bin"
  "$bin/leanexport" TriClusters -- Reopen.Door.Clear.Tri.Signed.exactSplit \
    Reopen.Door.Clear.Tri.Signed.conservation \
    Reopen.Door.Clear.Tri.Signed.forced \
    Reopen.Door.Clear.Tri.Signed.signedColor \
    Reopen.Door.Clear.Tri.Signed.menuColor \
    Reopen.Door.Clear.Tri.Signed.feeBound \
    Reopen.Door.Clear.Tri.Signed.permutationTest \
    Reopen.Door.Clear.Tri.Signed.twoPieces \
    Reopen.Door.Clear.Tri.Signed.weightOfBlocks \
    Reopen.Door.Clear.Tri.Signed.tiles \
    Reopen.Door.Clear.Tri.Signed.survivesOfFailure \
    Reopen.Door.Clear.Tri.Signed.fourth \
    Reopen.Door.Clear.Tri.Signed.noTiles \
    Reopen.Door.Clear.Tri.Signed.tiledTest \
    Reopen.Door.Clear.Tri.Signed.rootColor \
    Reopen.Door.Clear.Tri.Signed.roots \
    Reopen.Door.Clear.Tri.Signed.spacedBrooks \
    Reopen.Door.Clear.Tri.Signed.sharedRoots \
    Reopen.Door.Clear.Tri.Signed.twoLeaves \
    Reopen.Door.Clear.Tri.Signed.boundary \
    Reopen.Door.Clear.Tri.Signed.clusterRoots \
    Reopen.Door.Clear.Tri.Signed.mixedRoots \
    Reopen.Door.Clear.Tri.Signed.extendBoundary \
    Reopen.Door.Clear.Tri.Signed.align \
    Reopen.Door.Clear.Tri.Signed.forestRoots > "$work/theorems.jsonl"
  cat > "$work/nanoda.json" <<'JSON'
{
  "export_file_path": "theorems.jsonl",
  "use_stdin": false,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "num_threads": 2,
  "pp_declars": ["Reopen.Door.Clear.Tri.Signed.exactSplit", "Reopen.Door.Clear.Tri.Signed.conservation", "Reopen.Door.Clear.Tri.Signed.forced", "Reopen.Door.Clear.Tri.Signed.signedColor", "Reopen.Door.Clear.Tri.Signed.menuColor", "Reopen.Door.Clear.Tri.Signed.feeBound", "Reopen.Door.Clear.Tri.Signed.permutationTest", "Reopen.Door.Clear.Tri.Signed.twoPieces", "Reopen.Door.Clear.Tri.Signed.weightOfBlocks", "Reopen.Door.Clear.Tri.Signed.tiles", "Reopen.Door.Clear.Tri.Signed.survivesOfFailure", "Reopen.Door.Clear.Tri.Signed.fourth", "Reopen.Door.Clear.Tri.Signed.noTiles", "Reopen.Door.Clear.Tri.Signed.tiledTest", "Reopen.Door.Clear.Tri.Signed.rootColor", "Reopen.Door.Clear.Tri.Signed.roots", "Reopen.Door.Clear.Tri.Signed.spacedBrooks", "Reopen.Door.Clear.Tri.Signed.sharedRoots", "Reopen.Door.Clear.Tri.Signed.twoLeaves", "Reopen.Door.Clear.Tri.Signed.boundary", "Reopen.Door.Clear.Tri.Signed.clusterRoots", "Reopen.Door.Clear.Tri.Signed.mixedRoots", "Reopen.Door.Clear.Tri.Signed.extendBoundary", "Reopen.Door.Clear.Tri.Signed.align", "Reopen.Door.Clear.Tri.Signed.forestRoots"],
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
