#!/bin/bash
# the cases of k2x.py not yet refuted
cd "$(dirname "$0")"
python3 k2x.py PAT=I ROUNDS=${R:-80} TL=${TL:-100} ONLY=${I:-4,5,6,8,32} "$@" 2>&1 | grep "\->\|Error"
python3 k2x.py PAT=II ROUNDS=${R:-80} TL=${TL:-100} ONLY=${II:-4,7,8,9,10,13,17,43,62} "$@" 2>&1 | grep "\->\|Error"
