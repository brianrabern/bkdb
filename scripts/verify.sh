#!/usr/bin/env bash
# Database checks. Each Lean proof has its own verify.sh in proofs/k6-free or proofs/k7-minimum.
#   bash scripts/verify.sh          ledger integrity, rebuild, AT certificates, unit tests
#   bash scripts/verify.sh --full   also re-check every AT certificate (slower)
# Long recomputations (7-mule search, path clubs, GR2 classes) are listed in research/README.md;
# they are not run here.
set -euo pipefail
cd "$(dirname "$0")/.."
[ -f .venv/bin/activate ] && . .venv/bin/activate
export PYTHONPATH=.
echo "== ledger";           python3 tests/test_claims.py
echo "== rebuild";          python3 -m bkdb.build
echo "== unit tests";       python3 tests/test_at.py
if [ "${1:-}" = "--full" ]; then
  echo "== AT certificates (all)"; python3 -m bkdb.cli verify
else
  echo "== AT certificates (sample)"; python3 -m bkdb.cli verify --limit 200
fi
echo "== stats";            python3 -m bkdb.cli stats
