#!/bin/bash
# record runs for K2X.md section 8, after logs/k2x_final2.log
cd "$(dirname "$0")"
{ python3 k2x.py PAT=I ROUNDS=80 TL=150 ONLY=32 MID=1; python3 k2x.py PAT=II ROUNDS=80 TL=150 ONLY=17,62 MID=1; python3 k2x.py PAT=II ROUNDS=80 TL=150 ONLY=17,62 MID=2; } 2>&1 | grep "\->\|Error" > logs/k2x_mid.log
python3 k2x.py PAT=III ROUNDS=40 TL=300 ONLY=15 NAME=e 2>&1 | grep "\->\|Error" > logs/k2x_III15_name.log
python3 tie_selftest.py 3 > logs/tie_selftest.log 2>&1
python3 float_selftest.py > logs/float_selftest.log 2>&1
python3 hist_selftest.py 2 > logs/hist_selftest.log 2>&1
