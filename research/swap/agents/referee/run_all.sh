#!/bin/sh
# Reproduce every number in REPORT.md (single process, about 5 minutes).
cd "$(dirname "$0")"
g++ -O2 -o enum enum.cpp
python3 crosscheck.py            > crosscheck.out 2>&1
python3 run.py named             > named.out 2>&1
python3 run.py random 1 120 13   > random_1.out 2>&1
python3 run.py random 2 150 15   > random_2.out 2>&1
python3 run.py random9 1 40      > random9_1.out 2>&1
python3 run.py struct 1 150      > struct_1.out 2>&1
python3 run.py struct 2 150      > struct_2.out 2>&1
python3 run.py control C5vK3 C5vC5 MoservK2 'C5[22223]' 'C5[32323]' 'C5[K3]' C5vC5vK1 'C5[22223]vK3' K9 > control.out 2>&1
python3 run.py control2          > control2.out 2>&1
python3 swapcheck.py 200000      > swapcheck.out 2>&1
python3 dynamics.py 2000         > dynamics_named.out 2>&1
python3 dynamics.py 300 struct 1 150 > dynamics_struct.out 2>&1
