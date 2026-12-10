"""SQLite access layer."""
import sqlite3, json, os, hashlib, datetime
from . import graphs as gr
import networkx as nx

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DEFAULT = os.environ.get('BKDB_PATH', os.path.join(ROOT, 'bk.sqlite'))

def connect(path=None):
    path = path or DEFAULT
    con = sqlite3.connect(path); con.row_factory = sqlite3.Row
    con.execute('PRAGMA foreign_keys = ON')
    con.executescript(open(os.path.join(ROOT, 'schema.sql')).read())
    if 'files' not in [r[1] for r in con.execute('PRAGMA table_info(claims)')]:   # migrate pre-Dec-2026 databases
        con.execute('ALTER TABLE claims ADD COLUMN files TEXT')
    return con

def now(): return datetime.datetime.now().isoformat(timespec='seconds')
def sha_file(p): return hashlib.sha256(open(p, 'rb').read()).hexdigest()[:16]

def source(con, slug, kind, ref=None, notes=None):
    r = con.execute('SELECT id FROM sources WHERE slug=?', (slug,)).fetchone()
    if r: return r['id']
    return con.execute('INSERT INTO sources(slug,kind,ref,notes) VALUES(?,?,?,?)', (slug, kind, ref, notes)).lastrowid

class GraphStore:
    """Iso-aware graph insertion with an in-memory cache of buckets."""
    def __init__(self, con):
        self.con = con; self.buckets = {}
        for r in con.execute('SELECT id,g6,ckey FROM graphs'):
            self.buckets.setdefault(r['ckey'], []).append((r['id'], gr.from_g6(r['g6'])))
    def get(self, G, insert=True):
        """Return (graph_id, mapping) where mapping sends G's vertices to the stored representative's vertices."""
        G = nx.convert_node_labels_to_integers(G, ordering='sorted')
        k = gr.ckey(G)
        for gid, H in self.buckets.get(k, []):
            gm = nx.algorithms.isomorphism.GraphMatcher(G, H)
            if gm.is_isomorphic(): return gid, gm.mapping
        if not insert: return None, None
        g6 = gr.to_g6(G)
        gid = self.con.execute('INSERT INTO graphs(g6,ckey,n,m,degseq) VALUES(?,?,?,?,?)',
                               (g6, k, G.number_of_nodes(), G.number_of_edges(), gr.degseq(G))).lastrowid
        self.buckets.setdefault(k, []).append((gid, G))
        return gid, {v: v for v in G}

def add_config(con, gid, rule, verdict, method, source_id, cert=None, minimal=None, lists=None):
    con.execute('''INSERT OR IGNORE INTO configs(graph_id,rule,lists,verdict,method,cert,minimal,source_id)
                   VALUES(?,?,?,?,?,?,?,?)''', (gid, rule, json.dumps(lists) if lists else None, verdict, method,
                                               json.dumps(cert) if cert is not None else None, minimal, source_id))

def library(con, rule='d-1', methods=None, sources=None):
    """Reducible configurations as a gr.Library (deduplicated by graph)."""
    q = "SELECT c.id, g.g6, c.graph_id FROM configs c JOIN graphs g ON g.id=c.graph_id JOIN sources s ON s.id=c.source_id WHERE c.rule=? AND c.verdict='reducible'"
    args = [rule]
    if methods: q += ' AND c.method IN (%s)' % ','.join('?' * len(methods)); args += methods
    if sources: q += ' AND s.slug IN (%s)' % ','.join('?' * len(sources)); args += sources
    seen = set(); items = []
    for r in con.execute(q + ' ORDER BY c.id', args):
        if r['graph_id'] in seen: continue
        seen.add(r['graph_id']); items.append((r['id'], gr.from_g6(r['g6'])))
    lib = gr.Library(items)
    lib.fingerprint = hashlib.sha256(','.join(str(i) for i, _ in items).encode()).hexdigest()[:16]
    return lib

def record_run(slug, script, result, summary='', args='', library=None, seconds=None, artifact=None, path=None):
    """Call this at the end of any computation:  from bkdb.db import record_run; record_run('gr2-c3-r8', __file__, 'UNSAT', ...)"""
    import socket
    con = connect(path)
    con.execute('''INSERT INTO runs(slug,script,code_sha,args,library,host,started,seconds,result,summary,artifact)
                   VALUES(?,?,?,?,?,?,?,?,?,?,?) ON CONFLICT(slug) DO UPDATE SET result=excluded.result, summary=excluded.summary,
                   seconds=excluded.seconds, code_sha=excluded.code_sha, library=excluded.library''',
                (slug, os.path.basename(script), sha_file(script) if os.path.exists(script) else None, args, library,
                 socket.gethostname(), now(), seconds, result, summary, artifact))
    con.commit(); con.close()
