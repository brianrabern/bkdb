#!/bin/sh
# Reproduce REPORT4.md.  One job at a time; peak memory about 200 MB; about 6 minutes in total.
cd "$(dirname "$0")"
g++ -O2 -o enum3 enum3.cpp
python3 run4.py cross            > cross4.out 2>&1
python3 run4.py named            > named4.out 2>&1
python3 run4.py struct 1 150     > struct4.out 2>&1
python3 run4.py random 1 120 13  > random4.out 2>&1
python3 structure_A.py           > structure_A.out 2>&1
