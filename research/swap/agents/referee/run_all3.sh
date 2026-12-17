#!/bin/sh
# Reproduce REPORT3.md (2 cores at most; the twinall re-runs need about 2 GB each, run one at a time).
cd "$(dirname "$0")"
python3 structure_bf.py   > structure_bf.out 2>&1      # 3 s
python3 structure_nb.py   > structure_nb.out 2>&1      # < 1 s
python3 twinall_check.py B >  twinall_check.out 2>&1   # 47 s
python3 twinall_check.py A >> twinall_check.out 2>&1   # 106 s
python3 part2_r3.py       > part2_r3.out 2>&1          # 2 min
python3 part2_r3_detail.py > part2_r3_detail.out 2>&1  # 1 min
