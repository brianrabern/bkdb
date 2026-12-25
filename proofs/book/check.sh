#!/usr/bin/env bash
# Use the same Lean toolchain and compiled dependencies as the full theorem.
set -euo pipefail
cd "$(dirname "$0")/../bk9-core"
modules=(ThreeEdges Return Walk Exchanges Count BookEndgame Book HoldSets Support
         Separation Labels Direct Flow Supply Closed Routes FreeEight Initial Construction
         Carriers RegisterFour ReadFour EightPlaces CarrierLabels SameLabel SevenOrMore
         CanonicalRows NamedFrame Vacancy VacancyTurns VacancyClass VacancyBounds
         SharedSix VacancyFill VacancyRows VacancyBalance VacancySurplus SmallSupply Supplied
         CrossFree CrossFaces CrossSwap CrossIndex CrossSeed CrossCount CrossTriple Crossed RowMoves
         TreeContacts TreeDensity TreeShore ReleaseTree PairedMoves TreeBarrier PersistRelease TrialTree TrialLaw PairedTrial Persistent
         ShoreCapacity DomainWalk ActiveRow PairedRow Interior Reserved Qualification SinkRows BoardMoves FullRows Motion
         Pendant FixedClosure Layout Advance Simultaneous BoardWitness LocalShape WitnessBoard
         OreSlack OreWitness TwinTags SingleTip TerminalTip NineReturn OreResidue DetachFour Suppress SurvivingHighs
         HighPartition OwnedTriangles MarkRows SuppressionCensus FourLowEdges MatchingPalette
         TrianglePalette HighFork LocalGeometry TwinColour TwinWings IsolatedHigh
         SplitBridge BlockedTip NineOnly NineExposure OpenNine NineSeat NineLarge NineSix
         NoBridgeAfter NineEscape NineMinimum NineShift NinePair NineEndgame
         NineSpin NineTags NineBody NineCount NineAvoid NinePalette NineFan BookProof BookAudit)
# Book oleans come first on LEAN_PATH. Shadowing a core dependency can
# cause a cycle even when the book modules themselves are ordered.
for module in "${modules[@]}"; do
    if [[ -f "Proof/$module.lean" ]]; then
        echo "Rename ../book/$module.lean to avoid shadowing Proof/$module.lean" >&2
        exit 1
    fi
done
lake build CriticalDensity Reverse.Minimum Hitting Partition.FilledState Partition.Exit NoSecondFive LargeFive \
    Partition.FreeOption Partition.WingRows BlockedThirteen SplitHighs PairDegrees ThreeTipsGroups DirectParent
# Compare only after the standalone audit. Neither proof imports CompareAudit.
if [[ "${1:-}" == "--compare" ]]; then
    lake build AllDegrees
    modules+=(CompareAudit)
fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
deps=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$work:$deps"
for module in "${modules[@]}"; do
    lean -R ../book -o "$work/$module.olean" "../book/$module.lean" | tee "$work/$module.log"
    if grep -q 'sorryAx' "$work/$module.log"; then
        exit 1
    fi
done
