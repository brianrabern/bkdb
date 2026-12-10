#!/usr/bin/env bash
# Usage: ./run.sh setup | t7 | qbf | z3run   (logs go to *.log; safe to Ctrl-C and resume)
set -e; cd "$(dirname "$0")"
case "$1" in
 setup)
  python3 -m pip install --user python-sat networkx 2>/dev/null || python3 -m pip install --break-system-packages python-sat networkx
  gcc -O2 -o killer_small killer_small.c && gcc -O2 -o mulefilter mulefilter.c
  [ -f pp7_T7.qdimacs ] || gunzip -k pp7_T7.qdimacs.gz
  echo "setup ok" ;;
 t7)    # T=7 CEGAR, resumes from ppG7_*.json (13,464 clauses); 1e6 s budget
  SYM=1 KRIM=99 PPT=7 PAIRCAP=7 MULTI=300 python3 -u orbit_ppG.py 5 5 2 4 1000000 3 1 2>&1 | tee -a t7.log ;;
 qbf)   # same question as one QBF; needs depqbf (or caqe) on PATH
  ( command -v depqbf >/dev/null && depqbf pp7_T7.qdimacs || caqe pp7_T7.qdimacs ) 2>&1 | tee -a qbf.log ;;
 z3run) # 2xZ3 radius-2 proof run, resumes from proofsym_*.json
  SYM=1 KRIM=99 PAIRCAP=7 python3 -u orbit14.py 5 5 2 3 1000000 3 1 2>&1 | tee -a z3.log ;;
 *) echo "usage: $0 setup|t7|qbf|z3run" ;;
esac
