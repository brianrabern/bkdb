"""Run the refined path-club instances (survivors of all.txt with each T feeder split into T0/T1/T2).
Usage: python3 run_refined.py i/n      (shard i of n; resumable: skips instances already in refined_i.log)
Each line: index, instance, verdict, seconds. SAT witnesses go to refsat_<index>.json."""
import sys, re, ast, json, time, os
import pc
si, sk = map(int, (sys.argv[1] if len(sys.argv) > 1 else '0/1').split('/'))
TL = int(os.environ.get('TL', '900'))
surv = []
for l in open('all.txt'):
    m = re.match(r'\d+ (\(.*\)) (\w+) \d+s', l)
    if m and m.group(2) != 'UNSAT': surv.append(ast.literal_eval(m.group(1)))
ref = [r for f in surv for r in pc.refine(f)]
log = f'refined_{si}.log'
done = set(int(l.split()[0]) for l in open(log)) if os.path.exists(log) else set()
out = open(log, 'a')
for k, full in enumerate(ref):
    if k % sk != si or k in done: continue
    t0 = time.time(); r, w = pc.run(full, tl=TL, workers=1)
    out.write(f'{k} {full} {r} {time.time()-t0:.0f}s\n'); out.flush()
    if w: json.dump(dict(inst=full, wit=w), open(f'refsat_{k}.json', 'w'))
out.write(f'# shard {si}/{sk} done\n'); out.close()
