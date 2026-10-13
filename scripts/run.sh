#!/usr/bin/env bash
# Start a long job in the background, kept awake, logging to logs/<name>.log.   Survives closing the terminal.
#   bash scripts/run.sh exact   -> exact d1-choosability, all cores minus 2
#   bash scripts/run.sh gr2 3 8 -> GR2 symmetric class c=3 r=8
#   tail -f logs/*.log          -> watch;    pkill -f bkdb.jobs / pkill -f gr2orbit -> stop (results are kept)
set -euo pipefail
cd "$(dirname "$0")/.."; . .venv/bin/activate; mkdir -p logs
W=$(( $(sysctl -n hw.ncpu 2>/dev/null || nproc) - 2 )); [ "$W" -lt 1 ] && W=1
case "${1:-}" in
  exact) nohup caffeinate -dims python3 -m bkdb.jobs.exact_d1 --census deg9-nbhd-omega5-v2 --budgets 20000 200000 2000000 --workers "$W" >> logs/exact_d1.log 2>&1 & ;;
  gr2)   nohup caffeinate -dims python3 -u scripts/gr2orbit.py "$2" "$3" 100000 >> "logs/gr2_c$2_r$3.log" 2>&1 & ;;
  *) echo "usage: run.sh exact | gr2 C R"; exit 1 ;;
esac
echo "started; log in logs/"
