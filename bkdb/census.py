"""Re-run a census against the current library: every member is re-tested and the kill (with the killing config) recorded."""
import json
from . import db, graphs as gr

def rerun(con, from_slug, to_slug, description, lib, apex=0, progress=None):
    src = con.execute('SELECT id FROM censuses WHERE slug=?', (from_slug,)).fetchone()['id']
    con.execute('INSERT OR IGNORE INTO censuses(slug,description,library) VALUES(?,?,?)', (to_slug, description, lib.fingerprint))
    dst = con.execute('SELECT id FROM censuses WHERE slug=?', (to_slug,)).fetchone()['id']
    rows = con.execute('''SELECT m.graph_id, g.g6 FROM census_members m JOIN graphs g ON g.id=m.graph_id
                          WHERE m.census_id=? AND m.status='survives' ''', (src,)).fetchall()
    surv = 0
    for i, r in enumerate(rows):
        hit = lib.find_in(gr.from_g6(r['g6']))
        st, kb = ('killed', hit[0]) if hit else ('survives', None); surv += (hit is None)
        con.execute('INSERT OR REPLACE INTO census_members(census_id,graph_id,status,killed_by) VALUES(?,?,?,?)', (dst, r['graph_id'], st, kb))
        if progress and i % 200 == 0: progress(i, len(rows)); con.commit()
    con.commit(); return len(rows), surv
