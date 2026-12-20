# "Reducibility only": static facts + K6 + catalogue cuts; NO exchange cuts (no enlarging exchange, no sigma exchange,
# no tie closure, no virtual moves).  Usage: python3 red.py PAT=I ONLY=... ROUNDS=40 TL=60
import sys, os, runpy
H = '..'
sys.path.insert(0, H); os.chdir(H)
import hist
hist.Hist.view_violations = lambda self, *a, **k: []
hist.Hist.sigma_violations = lambda self, *a, **k: []
hist.Hist.vm_violations = lambda self, *a, **k: []
sys.argv = ['k2x.py'] + sys.argv[1:]
runpy.run_path(os.path.join(H, 'k2x.py'), run_name='__main__')
