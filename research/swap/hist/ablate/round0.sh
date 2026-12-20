#!/bin/bash
# Round-0 ablation of the K2 club-local computation: facts only (ROUNDS=0), one fact group switched off at a time.
# Run from research/swap/hist/ablate.  Output: out/<tag>_<PAT>.log
cd "$(dirname "$0")/.." || exit 1
O=ablate/out; mkdir -p $O
run() { HIST_OFF=$1 python3 k2x.py PAT=$2 ROUNDS=0 TL=60 OUT=$O/$3_$2.json > $O/$3_$2.log 2>&1; }
for P in I II III; do run "" $P base; done
for off in 6a L4c 5a F6 C1 S; do for P in I II III; do run $off $P off$off; done; done
