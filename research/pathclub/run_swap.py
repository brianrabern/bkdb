"""v5 survivors (SAT or TIMEOUT in v5_*.log) rerun with the swap lemmas of research/swap/README.md:
Lemma 2 (SWAP), single-vertex minimality (F6) and the Slot Lemma for the final refill (SLOT).
Usage: python3 run_swap.py i/n   (resumable; TL env = seconds per instance, default 3600)
Verdicts in swap_<i>.log, witnesses in swapsat_<index>.json. SAT is only a candidate (see docs/STATUS.md section 8)."""
import sys, re, ast, json, time, os, glob
for k in ('SWAP', 'F6', 'SLOT'): os.environ[k] = '1'
import pc
si, sk = map(int, (sys.argv[1] if len(sys.argv) > 1 else '0/1').split('/'))
TL = int(os.environ.get('TL', '3600'))
todo = {}
for f in glob.glob('v5_*.log'):
    for l in open(f):
        m = re.match(r'(\d+) (\(.*\)) (\w+) \d+s', l)
        if m and m.group(3) != 'UNSAT': todo[int(m.group(1))] = ast.literal_eval(m.group(2))
log = f'swap_{si}.log'
done = set(int(l.split()[0]) for l in open(log) if l[0] != '#') if os.path.exists(log) else set()
out = open(log, 'a')
for j, k in enumerate(sorted(todo)):
    if j % sk != si or k in done: continue
    t0 = time.time(); r, w = pc.run(todo[k], tl=TL, workers=1)
    out.write(f'{k} {todo[k]} {r} {time.time()-t0:.0f}s\n'); out.flush()
    if w: json.dump(dict(inst=todo[k], wit=w), open(f'swapsat_{k}.json', 'w'))
out.write(f'# shard {si}/{sk} done; total {len(todo)}\n'); out.close()
