#!/usr/bin/env bash
# Run from proofs/bk9-core after lake build LowSplit ForcedEdge.
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work:${LEAN_PATH:?run with lake env bash verify-agreement.sh}"
lean --version
for f in AgreementFrame AgreementPeel AgreementOre AgreementTest AgreementBoundary AgreementBridge \
    AgreementCommon AgreementTwins AgreementDiamond AgreementGrid AgreementCriterion AgreementFuse; do
  echo "$f"
  lean -DwarningAsError=true -o "$work/$f.olean" "$f.lean"
done
cat > "$work/Audit.lean" <<'LEAN'
import AgreementBridge
import AgreementFuse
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
LEAN
lean -DwarningAsError=true "$work/Audit.lean"
