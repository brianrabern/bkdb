"""Re-run the refined instances that were not UNSAT, now also with Lemma 4(2) for every active vertex.
Usage: python3 run_v2.py i/n   (resumable). Verdicts in v3_<i>.log, witnesses in v3sat_<index>.json."""
import sys, re, ast, json, time, os, glob
import pc
si, sk = map(int, (sys.argv[1] if len(sys.argv) > 1 else '0/1').split('/'))
TL = int(os.environ.get('TL', '900'))
todo = {}
for f in glob.glob('v2_*.log'):
    for l in open(f):
        m = re.match(r'(\d+) (\(.*\)) (\w+) \d+s', l)
        if m and m.group(3) != 'UNSAT': todo[int(m.group(1))] = ast.literal_eval(m.group(2))
log = f'v3_{si}.log'
done = set(int(l.split()[0]) for l in open(log) if l[0] != '#') if os.path.exists(log) else set()
out = open(log, 'a')
for j, k in enumerate(sorted(todo)):
    if j % sk != si or k in done: continue
    t0 = time.time(); r, w = pc.run(todo[k], tl=TL, workers=1)
    out.write(f'{k} {todo[k]} {r} {time.time()-t0:.0f}s\n'); out.flush()
    if w: json.dump(dict(inst=todo[k], wit=w), open(f'v3sat_{k}.json', 'w'))
out.write(f'# shard {si}/{sk} done\n'); out.close()
