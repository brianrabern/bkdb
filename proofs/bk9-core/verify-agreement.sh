#!/usr/bin/env bash
# Run from proofs/bk9-core after lake build LowSplit ForcedEdge.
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
    TriPalette; do
  echo "$f"
  lean -DwarningAsError=true -o "$work/$f.olean" "$f.lean"
done
for f in AgreementFrame AgreementPeel AgreementOre AgreementTest AgreementBoundary AgreementBridge \
    AgreementCommon AgreementTwins AgreementDiamond AgreementGrid AgreementCriterion AgreementFuse AgreementParity \
    AgreementEnds AgreementSwitch AgreementDirect AgreementCap AgreementMatching AgreementLowPort AgreementTrio \
    AgreementChoice AgreementComponent; do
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
LEAN
lean -DwarningAsError=true "$work/Audit.lean"
