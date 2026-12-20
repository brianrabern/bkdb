#!/bin/bash
# Full re-run of the K2 computation with the engine as corrected after referee reports 6 K2 and 7
# (ghost ordering by kind; clause fixes A, A', B, C, D).  Two streams, one per core:  bash k2x_final4.sh A  /  B
# Base model for every case except the five that need more (I 4, I 8, I 32; II 13, II 17, II 62; III 15), then those.
cd "$(dirname "$0")"
seq_except() { python3 -c "import sys; print(','.join(str(i) for i in range(int(sys.argv[1])) if str(i) not in sys.argv[2].split(',')))" "$1" "$2"; }
if [ "$1" = A ]; then
  { python3 k2x.py PAT=I ROUNDS=80 TL=150 ONLY=$(seq_except 36 4,8,32) OUT=logs/k2x_final4_I.json
    python3 k2x.py PAT=III ROUNDS=80 TL=150 ONLY=$(seq_except 80 15) OUT=logs/k2x_final4_III.json
    python3 k2x.py PAT=I ONLY=4 ROUNDS=200 TL=200
    python3 k2x.py PAT=I ONLY=32 ROUNDS=80 TL=150 MID=1
    python3 k2x.py PAT=III ONLY=15 ROUNDS=40 TL=300 NAME=e
    python3 k2x_club.py ONLY=I8 SUB=1,2,3 ROUNDS=80 TL=150
    python3 k2x_club.py ONLY=I8C ROUNDS=80 TL=150
  } 2>&1 | grep -- "->\|Error\|Counter" > logs/k2x_final4_A.log
else
  { python3 k2x.py PAT=II ROUNDS=80 TL=150 ONLY=$(seq_except 73 13,17,62) OUT=logs/k2x_final4_II.json
    python3 k2x.py PAT=II ONLY=17,62 ROUNDS=80 TL=150 MID=1
    python3 k2x_club.py ONLY=II13 ROUNDS=200 TL=200
    python3 k2x_club.py ONLY=II13C ROUNDS=80 TL=150
    python3 k2x_club.py ONLY=II62 ROUNDS=200 TL=200
    python3 k2x_club.py ONLY=II62C ROUNDS=80 TL=150
    python3 k2x_club.py ONLY=II17 SUB=1,2,3,4,5 ROUNDS=80 TL=150
    python3 k2x_club.py ONLY=II17C ROUNDS=80 TL=150
  } 2>&1 | grep -- "->\|Error\|Counter" > logs/k2x_final4_B.log
fi
