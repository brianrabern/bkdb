"""Rebuild bk.sqlite from data/ (idempotent).  python -m bkdb.build"""
import os, socket
from . import db, ingest
D = os.path.join(db.ROOT, 'data')
def main():
    con = db.connect(); P = lambda *a: os.path.join(D, *a)
    print('ours AT minimal catalogue:', ingest.import_g6_configs(con, P('catalogue', 'd1AT_minimal_6to9.g6'), 'ours-at-minimal-6to9', 'computation',
          'kill/atenum.py exhaustive d1-AT minimal graphs on 6-9 vertices', 'AT', minimal=1))
    print('orbit14 killers:', ingest.import_g6_configs(con, P('catalogue', 'orbit14_killers.g6'), 'ours-orbit14-killers', 'computation',
          'orbit14_fast.py killer_small (AT) on K5-blowup classes', 'AT'))
    ref = open(P('rabern_graphdata', 'COMMIT')).read().strip()[:12]
    print('Rabern graphdata:', ingest.import_landon(con, P('rabern_graphdata'), ref))
    print('census deg8:', ingest.import_census(con, 'deg8-patterns', 'Closed nbhds N[v] of degree-8 v in a 9-mule, omega<=5, not AT-reducible (8 of 97 cross patterns)', P('census', 'deg8_patterns.g6'), 8))
    print('census deg9 v1:', ingest.import_census(con, 'deg9-nbhd-omega5-v1', 'Closed nbhds N[v] of degree-9 v, omega<=5: all 9-vertex X with omega(X)=4 (nauty), surviving AT + ours-at-minimal library', P('census', 'deg9_nbhd_omega5_v1.g6'), 9))
    print('gr2 runs:', ingest.import_gr2_logs(con, P('logs'), P('logs', 'gr2orbit.py'), 'brian-mac'))
    print('claims:', ingest.import_claims(con, os.path.join(db.ROOT, 'claims.json')))
    from . import results; print('job results (data/results):', results.load(con))
if __name__ == '__main__': main()
