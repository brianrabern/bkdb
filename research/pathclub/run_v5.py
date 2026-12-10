"""Survivors of v3, each K feeder split into K0/KK/KT, with the full current engine
(Lemma 4(2) for all active vertices, general End Lemma, one-step lookahead).
Instances already UNSAT in v4_*.log are skipped (UNSAT is stable under added constraints).
Usage: python3 run_v5.py i/n (resumable). Verdicts in v5_<i>.log, witnesses in v5sat_<index>.json."""
import sys, re, ast, json, time, os, glob
import pc
si, sk = map(int, (sys.argv[1] if len(sys.argv) > 1 else '0/1').split('/'))
TL = int(os.environ.get('TL', '900'))
def read(pat):
    d = {}
    for f in glob.glob(pat):
        for l in open(f):
            m = re.match(r'(\d+) (\(.*\)) (\w+) \d+s', l)
            if m: d[int(m.group(1))] = (ast.literal_eval(m.group(2)), m.group(3))
    return d
surv = {k: v[0] for k, v in read('v3_*.log').items() if v[1] != 'UNSAT'}
todo = [r for k in sorted(surv) for r in pc.refine2(surv[k])]
dead = {v[0] for v in read('v4_*.log').values() if v[1] == 'UNSAT'}
log = f'v5_{si}.log'
done = set(int(l.split()[0]) for l in open(log) if l[0] != '#') if os.path.exists(log) else set()
out = open(log, 'a')
for j, full in enumerate(todo):
    if j % sk != si or j in done or full in dead: continue
    t0 = time.time(); r, w = pc.run(full, tl=TL, workers=1)
    out.write(f'{j} {full} {r} {time.time()-t0:.0f}s\n'); out.flush()
    if w: json.dump(dict(inst=full, wit=w), open(f'v5sat_{j}.json', 'w'))
out.write(f'# shard {si}/{sk} done; total {len(todo)}, skipped as already UNSAT {len(dead)}\n'); out.close()
