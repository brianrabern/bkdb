#!/usr/bin/env bash
# Run from proofs/bk9-core after lake build LowSplit ForcedEdge StaticColour.
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work:${LEAN_PATH:?run with lake env bash verify-agreement.sh}"
lean --version
for f in Fork Layer JointWidth RainbowDoor RainbowSearch RainbowWall RainbowCount \
    Veto VetoCount VetoTrail VetoChange VetoBranch VetoTurn \
    ClearSlide ClearExit ClearCount ClearRepair ClearGraph \
    LowSlide LowMark LowExit LowCompare LowLeaf LowCount LowBoundary LowShape LowGraph \
    TriPeel TriForce TriExtend TriDouble TriBlank TriFork TriLift TriCore \
    TriTour TriNinth TriTransport TriSplit TriGuard TriFirst TriClaim TriPrice TriBalance TriEscape \
    TriGate TriBill TriCut TriTen TriReserve TriSecond \
    TriPalette TriLoad TriMenu TriStrip TriSix TriSigned TriTiles TriRoots PairClosure; do
  echo "$f"
  lean -DwarningAsError=true -o "$work/$f.olean" "$f.lean"
done
for f in AgreementFrame AgreementPeel AgreementOre AgreementTest AgreementBoundary AgreementBridge \
    AgreementCommon AgreementTwins AgreementDiamond AgreementGrid AgreementCriterion AgreementFuse AgreementParity \
    AgreementEnds AgreementSwitch AgreementDirect AgreementCap AgreementMatching AgreementFan AgreementLowPort AgreementTrio \
    AgreementChoice AgreementComponent AgreementSignal AgreementBundle AgreementPalette AgreementDescent AgreementReopen \
    AgreementGate AgreementWeight AgreementReverse AgreementRoot AgreementLift \
    AgreementBarrier AgreementAvoid AgreementMinority AgreementSolo AgreementThree AgreementTripod \
    AgreementTree AgreementSeparate AgreementTight AgreementStep AgreementIntersection AgreementThird AgreementReach AgreementIsolation \
    AgreementAppend AgreementOutside AgreementExhaust \
    AgreementCross AgreementReplace AgreementCenter AgreementDistrict AgreementTerritory AgreementZones AgreementBranches \
    AgreementShore AgreementNarrow AgreementCascade AgreementDetour AgreementBypass AgreementTwoLow \
    AgreementStart AgreementCutEdge AgreementEdgeRows AgreementBalanced AgreementEdgeResult AgreementNeighbour \
    AgreementShared AgreementDiagonal AgreementRecombine AgreementOneColour AgreementCover AgreementBudget \
    AgreementCommonColour AgreementUnique AgreementObstruction \
    AgreementTileGlue AgreementWholeBlocks AgreementTileTest AgreementIsolated AgreementTileCover \
    AgreementFrozen AgreementRequests AgreementPeers AgreementForkSide AgreementUniform AgreementCyclePacking \
    AgreementTrim AgreementCubic AgreementMerge AgreementOwners AgreementMarriage AgreementLocalPins AgreementPinCover; do
  echo "$f"
  lean -DwarningAsError=true -o "$work/$f.olean" "$f.lean"
done
cat > "$work/Audit.lean" <<'LEAN'
import AgreementBridge
import AgreementFuse
import AgreementParity
import AgreementMatching
import AgreementLowPort
import AgreementTrio
import AgreementChoice
import AgreementComponent
import AgreementExhaust
import AgreementCenter
import AgreementTwoLow
import AgreementTileCover
import AgreementCyclePacking
import AgreementPinCover
open BK9.V3.Agreement
#print Frame
#print Smaller
#print Test
#check terminal
#check forced_ore
#check criterion
#print axioms terminal
#print axioms forced_ore
#print axioms ofSeparator
#print axioms criterion
#check Least.star
#check Least.fourDistinct
#print axioms Least.connected
#print axioms Least.star
#print axioms Least.fourDistinct
#check Least.witness
#check Witness.saturated
#check Witness.neighbor
#print axioms Least.witness
#print axioms Witness.saturated
#print axioms Witness.nonOre
#print axioms Witness.single
#print axioms Witness.neighbor
#check Least.twins
#print axioms Least.twins
#check Least.noDiamond
#print axioms Least.noDiamond
#check Least.flexible
#print axioms Least.flexible
#check Grid.four
#print axioms Grid.four
#check Common.highClique
#print axioms Common.highClique
#check Common.toTest
#print axioms Common.toTest
#check Least.noOverlap
#print axioms Least.noOverlap
#check overlapCriterion
#print axioms overlapCriterion
#check Least.rainbow
#print axioms Least.rainbow
#check Least.together
#print axioms Least.together
#check Least.scattered
#print axioms Least.scattered
#check Column.three
#print axioms Column.three
#check twoChoices
#print axioms twoChoices
#check oneShort
#print axioms oneShort
#check contactTriangle
#print axioms contactTriangle
#check markedEnd
#print axioms markedEnd
#check leafTurn
#print axioms leafTurn
#check Turn.apart
#print axioms Turn.apart
#check Turn.leaf
#print axioms Turn.leaf
#check Least.noTurn
#print axioms Least.noTurn
#check Least.direct
#print axioms Least.direct
#check Least.threeContacts
#print axioms Least.threeContacts
#check Least.capContacts
#print axioms Least.capContacts
#check Least.contactClique
#print axioms Least.contactClique
#check Least.simultaneous
#print axioms Least.simultaneous
#check Least.lowPort
#print axioms Least.lowPort
#check Fan.once
#print axioms Fan.once
#check Fan.agree
#print axioms Fan.agree
#check Fan.cover
#print axioms Fan.cover
#check Least.trio
#print axioms Least.trio
#check Fan.choice
#print axioms Fan.choice
#check Witness.closed
#print axioms Witness.closed
#check Witness.remote
#print axioms Witness.remote
#check Least.whole
#print axioms Least.whole
#check Column.sharp
#print axioms Column.sharp
#check Least.mixed
#print axioms Least.mixed
#check Piece.single
#print axioms Piece.single
#check Piece.signal_eq
#print axioms Piece.signal_eq
#check Bundle.budget
#print axioms Bundle.budget
#check Bundle.palette
#print axioms Bundle.palette
#check Bundle.trace
#print axioms Bundle.trace
#check Bundle.atMostTwo
#print axioms Bundle.atMostTwo
#check Bundle.reopen
#print axioms Bundle.reopen
#check Bundle.noShared
#print axioms Bundle.noShared
#check trim
#print axioms trim
#check twoPieces
#print axioms twoPieces
#check Least.gate
#print axioms Least.gate
#check Piece.balance
#print axioms Piece.balance
#check Bundle.reverseFail
#print axioms Bundle.reverseFail
#check Bundle.equalLoad
#print axioms Bundle.equalLoad
#check unitLoad
#print axioms unitLoad
#check Bundle.uniqueDiagonal
#print axioms Bundle.uniqueDiagonal
#check Bundle.lift
#print axioms Bundle.lift
#check Bundle.oneOf
#print axioms Bundle.oneOf
#check Piece.barrier
#print axioms Piece.barrier
#check Bundle.avoid
#print axioms Bundle.avoid
#check Column.noSolo
#print axioms Column.noSolo
#check Piece.three
#print axioms Piece.three
#check Bundle.noTripods
#print axioms Bundle.noTripods
#check TreeOfThree.needed
#print axioms TreeOfThree.needed
#check Trio.separate
#print axioms Trio.separate
#check Bundle.tight
#print axioms Bundle.tight
#check Apart.tight
#print axioms Apart.tight
#print Step
#check singleDeletion
#print axioms singleDeletion
#check Least.intersection
#print axioms Least.intersection
#check Fan.intersection
#print axioms Fan.intersection
#check Bundle.twoFree
#print axioms Bundle.twoFree
#check Bundle.prescribe
#print axioms Bundle.prescribe
#check Bundle.third
#print axioms Bundle.third
#check Bundle.reach
#print axioms Bundle.reach
#check Bundle.noThird
#print axioms Bundle.noThird
#check Bundle.fixedNeighbor
#print axioms Bundle.fixedNeighbor
#check Bundle.isolation
#print axioms Bundle.isolation
#check Bundle.append
#print axioms Bundle.append
#check Bundle.noFurther
#print axioms Bundle.noFurther
#check Bundle.noCommonOutside
#print axioms Bundle.noCommonOutside
#check Bundle.remote
#print axioms Bundle.remote
#check Bundle.exhaust
#print axioms Bundle.exhaust
#check Least.crossed
#print axioms Least.crossed
#check Replacement.frame
#print axioms Replacement.frame
#check Replacement.terminal
#print axioms Replacement.terminal
#check Least.replace
#print axioms Least.replace
#check Least.twoEdges
#print axioms Least.twoEdges
#check Fan.obstruction
#print axioms Fan.obstruction
#check Fan.nonisolated
#print axioms Fan.nonisolated
#check District.guard
#print axioms District.guard
#check District.bridge
#print axioms District.bridge
#check twoDistricts
#print axioms twoDistricts
#check territories
#print axioms territories
#check Least.screen
#print axioms Least.screen
#check Least.span
#print axioms Least.span
#check Piece.full
#print axioms Piece.full
#check District.branch
#print axioms District.branch
#check Least.branches
#print axioms Least.branches
#check Fan.branches
#print axioms Fan.branches
#check Shore.lock
#print axioms Shore.lock
#check Narrow.row
#print axioms Narrow.row
#check Narrow.three
#print axioms Narrow.three
#check Narrow.side
#print axioms Narrow.side
#check Narrow.drop
#print axioms Narrow.drop
#check Shore.descend
#print axioms Shore.descend
#check TriplePin.minimize
#print axioms TriplePin.minimize
#check MinimalPins.detour
#print axioms MinimalPins.detour
#check MinimalPins.avoidThird
#print axioms MinimalPins.avoidThird
#check MinimalPins.bypass
#print axioms MinimalPins.bypass
#check MinimalPins.ends
#print axioms MinimalPins.ends
#check Fan.detour
#print axioms Fan.detour
#check MinimalPins.twoLow
#print axioms MinimalPins.twoLow
#check Least.fork
#print axioms Least.fork
#check LowBridge.outcome
#print axioms LowBridge.outcome
#check Least.bridgeCases
#print axioms Least.bridgeCases
#check Least.bridgePins
#print axioms Least.bridgePins
#check RainbowOn.balanced
#print axioms RainbowOn.balanced
#check balancedNeighbours
#print axioms balancedNeighbours
#check Least.aroundOrPins
#print axioms Least.aroundOrPins
#check Least.shared
#print axioms Least.shared
#check Least.disconnectedLows
#print axioms Least.disconnectedLows
#check Column.sized
#print axioms Column.sized
#check Column.recombine
#print axioms Column.recombine
#check Piece.oneColour
#print axioms Piece.oneColour
#check cover_iff
#print axioms cover_iff
#check reserveColours
#print axioms reserveColours
#check Least.budget
#print axioms Least.budget
#check Least.cost
#print axioms Least.cost
#check Least.twoLimited
#print axioms Least.twoLimited
#check TwoPieces.only
#print axioms TwoPieces.only
#check TwoPieces.free
#print axioms TwoPieces.free
#check TwoPieces.fixed
#print axioms TwoPieces.fixed
#check irredundant
#print axioms irredundant
#check Least.obstruction
#print axioms Least.obstruction
#check of_no_obstruction
#print axioms of_no_obstruction
#check Column.splice
#print axioms Column.splice
#check Column.layout
#print axioms Column.layout
#check Column.Layout.fits
#print axioms Column.Layout.fits
#check Column.Layout.realize
#print axioms Column.Layout.realize
#check Column.exactTest
#print axioms Column.exactTest
#check criticalBox
#print axioms criticalBox
#check Least.threeClasses
#print axioms Least.threeClasses
#check Least.isolated
#print axioms Least.isolated
#check criticalCover
#print axioms criticalCover
#check Least.tileObstruction
#print axioms Least.tileObstruction
#check of_no_tile_cover
#print axioms of_no_tile_cover
#check freeze
#print axioms freeze
#check Frozen.occupied
#print axioms Frozen.occupied
#check Frozen.clash
#print axioms Frozen.clash
#check Duo.pin
#print axioms Duo.pin
#check Duo.side
#print axioms Duo.side
#check Duo.shared
#print axioms Duo.shared
#check Least.noSplitPeer
#print axioms Least.noSplitPeer
#check Duo.requirePeer
#print axioms Duo.requirePeer
#check Duo.forceEnd
#print axioms Duo.forceEnd
#check Least.forkSide
#print axioms Least.forkSide
#check Frozen.universal
#print axioms Frozen.universal
#check Least.uniformCycle
#print axioms Least.uniformCycle
#check Least.withCycles
#print axioms Least.withCycles
#check Least.threeOfFour
#print axioms Least.threeOfFour
#check Least.endWithCycles
#print axioms Least.endWithCycles
#check Triples.trim
#print axioms Triples.trim
#check Triples.System.cubic
#print axioms Triples.System.cubic
#check Triples.System.merge
#print axioms Triples.System.merge
#check Triples.System.solve
#print axioms Triples.System.solve
#check Least.safeRow
#print axioms Least.safeRow
#check Least.arrange
#print axioms Least.arrange
#check Least.shortage
#print axioms Least.shortage
#check Least.escape
#print axioms Least.escape
#check Least.threeNarrow
#print axioms Least.threeNarrow
#check Least.localPins
#print axioms Least.localPins
#check Least.leaveOne
#print axioms Least.leaveOne
#check Least.pinCover
#print axioms Least.pinCover
#check Least.fourPins
#print axioms Least.fourPins
#check Least.noLongCycle
#print axioms Least.noLongCycle
LEAN
lean -DwarningAsError=true "$work/Audit.lean"
