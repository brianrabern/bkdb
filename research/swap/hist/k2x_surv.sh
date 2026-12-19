#!/bin/bash
cd "$(dirname "$0")"
tag=$1; shift
python3 k2x.py PAT=III ROUNDS=80 TL=60 ONLY=0,7,15 "$@" 2>&1 | grep "\->\|Error"
python3 k2x.py PAT=I ROUNDS=80 TL=60 ONLY=4,5,6,7,8,32 "$@" 2>&1 | grep "\->\|Error"
python3 k2x.py PAT=II ROUNDS=80 TL=60 ONLY=4,7,8,9,10,13,14,17,43,62,63 "$@" 2>&1 | grep "\->\|Error"
