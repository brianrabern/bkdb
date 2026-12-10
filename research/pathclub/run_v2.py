"""Re-run the refined instances that were not UNSAT, now with the club-path integrity constraints.
Usage: python3 run_v2.py i/n   (resumable). Verdicts in v2_<i>.log, witnesses in v2sat_<index>.json."""
import sys, re, ast, json, time, os, glob
import pc
si, sk = map(int, (sys.argv[1] if len(sys.argv) > 1 else '0/1').split('/'))
TL = int(os.environ.get('TL', '900'))
todo = {}
for f in glob.glob('refined_*.log'):
    for l in open(f):
        m = re.match(r'(\d+) (\(.*\)) (\w+) \d+s', l)
        if m and m.group(3) != 'UNSAT': todo[int(m.group(1))] = ast.literal_eval(m.group(2))
log = f'v2_{si}.log'
done = set(int(l.split()[0]) for l in open(log) if l[0] != '#') if os.path.exists(log) else set()
out = open(log, 'a')
for j, k in enumerate(sorted(todo)):
    if j % sk != si or k in done: continue
    t0 = time.time(); r, w = pc.run(todo[k], tl=TL, workers=1)
    out.write(f'{k} {todo[k]} {r} {time.time()-t0:.0f}s\n'); out.flush()
    if w: json.dump(dict(inst=todo[k], wit=w), open(f'v2sat_{k}.json', 'w'))
out.write(f'# shard {si}/{sk} done\n'); out.close()
