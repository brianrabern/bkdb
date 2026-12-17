#!/bin/sh
# Reproduce every number in REPORT2.md (single process, about 4 minutes).  Needs round-1 files (check.py, run.py, enum).
cd "$(dirname "$0")"
g++ -O2 -o enum enum.cpp; g++ -O2 -o enum2 enum2.cpp
python3 run2.py named            > named2.out 2>&1
python3 run2.py struct 1 150     > struct2_1.out 2>&1
python3 run2.py random 1 120 13  > random2_1.out 2>&1
python3 dynamics2.py 2000        > dynamics2_named.out 2>&1
python3 dynamics2.py 300 struct 1 150 > dynamics2_struct.out 2>&1
python3 dynamics2_focus.py 20000 > dynamics2_focus.out 2>&1
python3 swapcheck2.py 60000      > swapcheck2.out 2>&1
