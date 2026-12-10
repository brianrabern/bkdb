#!/bin/bash
# usage: ./run.sh tri CAP   -> alpha=4 TRI route n=27,26,25 (BK alpha<=4)
# setup: python3 -m pip install --user python-sat networkx
#        ./run.sh status
cd "$(dirname "$0")"; export LOCDIR=$PWD/local
C=${CORES:-$(sysctl -n hw.ncpu 2>/dev/null || nproc)}
status(){ for n in 25 26 27; do python3 - $n <<'P'
import json,sys,glob
n=sys.argv[1]; tot=len(json.load(open(f'a4/pat_{n}_4.json')))
d=set();t=set();f=0
for fn in glob.glob(f'a4/n{n}*.jsonl'):
    for l in open(fn):
        x=json.loads(l); d.add(json.dumps(x['p'])); f+=x['r'][0]=='FOUND'
for fn in glob.glob(f'a4/n{n}*.jsonl.timeout'):
    for l in open(fn): t.add(json.dumps(json.loads(l)['p']))
print(n,'done',len(d),'/',tot,'timeouts-pending',len(t-d),'FOUND',f)
P
done; }
case "$1" in
 status) status;;
 tri) CAP=${2:-120}
   for n in 27 26 25; do
     DF=$(ls a4/n${n}*.jsonl | tr '\n' ',')
     for ((i=0;i<C;i++)); do
       SHARD="$i/$C" DONEFILES="$DF" PATCAP=$CAP LOCAL=1 EAGER=1 ${RETRY:+RETRY=1} nohup python3 gK2F.py $n 4 6 7 a4/n${n}_w$i.jsonl > a4/n${n}_w$i.out 2>&1 &
     done; wait
   done; status;;
esac
