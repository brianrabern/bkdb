#!/usr/bin/env bash
# One-time setup on a new machine:   git clone https://github.com/brianrabern/bkdb.git && cd bkdb && bash scripts/setup.sh
set -euo pipefail
cd "$(dirname "$0")/.."
python3 -m venv .venv
. .venv/bin/activate
pip install -q --upgrade pip
pip install -q -e .
bkdb build                                   # rebuild bk.sqlite from data/ (incl. data/results/*.jsonl)
bkdb verify                                  # fills + independently checks AT witnesses and bad-assignment certificates
bkdb census-rerun deg9-nbhd-omega5-v1 deg9-nbhd-omega5-v2
bkdb census-rerun deg8-patterns deg8-patterns-v2
bkdb library --out data/library_d1.g6        # flat library file for scripts/gr2orbit.py
bkdb stats
echo "setup OK.  Activate with:  . .venv/bin/activate"
