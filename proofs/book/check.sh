#!/usr/bin/env bash
# Use the same Lean toolchain and compiled dependencies as the full theorem.
set -euo pipefail
cd "$(dirname "$0")/../bk9-core"
lake build CriticalDensity Reverse.Minimum Hitting Partition.FilledState Partition.Exit
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
deps=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$work:$deps"
for module in ThreeEdges Return Walk Exchanges Count Endgame Book HoldSets Support Separation Labels Construction; do
    lean -R ../book -o "$work/$module.olean" "../book/$module.lean" | tee "$work/$module.log"
    if grep -q 'sorryAx' "$work/$module.log"; then
        exit 1
    fi
done
