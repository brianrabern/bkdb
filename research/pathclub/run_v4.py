"""Survivors of v3 (rerun with End Lemma for all active K4 vertices), each K feeder split into K0/KK/KT.
Usage: python3 run_v4.py i/n (resumable). Verdicts in v4_<i>.log, witnesses in v4sat_<index>.json."""
import sys, re, ast, json, time, os, glob
import pc
si, sk = map(int, (sys.argv[1] if len(sys.argv) > 1 else '0/1').split('/'))
TL = int(os.environ.get('TL', '900'))
surv = {}
for f in glob.glob('v3_*.log'):
    for l in open(f):
        m = re.match(r'(\d+) (\(.*\)) (\w+) \d+s', l)
        if m and m.group(3) != 'UNSAT': surv[int(m.group(1))] = ast.literal_eval(m.group(2))
todo = [r for k in sorted(surv) for r in pc.refine2(surv[k])]
log = f'v4_{si}.log'
done = set(int(l.split()[0]) for l in open(log) if l[0] != '#') if os.path.exists(log) else set()
out = open(log, 'a')
for j, full in enumerate(todo):
    if j % sk != si or j in done: continue
    t0 = time.time(); r, w = pc.run(full, tl=TL, workers=1)
    out.write(f'{j} {full} {r} {time.time()-t0:.0f}s\n'); out.flush()
    if w: json.dump(dict(inst=full, wit=w), open(f'v4sat_{j}.json', 'w'))
out.write(f'# shard {si}/{sk} done total {len(todo)}\n'); out.close()
