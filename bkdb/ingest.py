"""Importers for existing artefacts.  Each importer is idempotent (configs are UNIQUE per graph/rule/verdict/method/source)."""
import json, re, os, glob, socket
from . import db, graphs as gr

def g6_lines(path):
    for line in open(path):
        s = line.split()
        if s: yield s[0]

def import_g6_configs(con, path, source_slug, kind, ref, method, verdict='reducible', rule='d-1', minimal=None, notes=None):
    sid = db.source(con, source_slug, kind, ref, notes); gs = db.GraphStore(con); n = 0
    for s in g6_lines(path):
        gid, _ = gs.get(gr.from_g6(s)); db.add_config(con, gid, rule, verdict, method, sid, minimal=minimal); n += 1
    con.commit(); return n

def landon_bitstrings(path):
    """Rabern graphdata .txt: UTF-16 file, one upper-triangle row-major adjacency bitstring per line."""
    import networkx as nx
    t = open(path, 'rb').read().decode('utf-16')
    for s in t.split():
        m = len(s); n = int(round((1 + (1 + 8 * m) ** .5) / 2)); G = nx.Graph(); G.add_nodes_from(range(n)); k = 0
        for i in range(n):
            for j in range(i + 1, n):
                if s[k] == '1': G.add_edge(i, j)
                k += 1
        yield s, G

LANDON_SETS = {   # set -> (rule, method, note)   -- semantics read from WebGraphs/Console/FindChoosables.cs
    'AT':      ('d-1',      'AT',              'paintable check then AT orientation search (useDerivative coefficient)'),
    'offline': ('d-1',      'exact-choosable', 'exact search over all pot sizes < n; only graphs with alpha<=2 were searched'),
    'online':  ('d-1',      'paintable',       'online (paintability) check, implies choosable'),
    '2fold':   ('b-fold:2', 'paintable',       '(2d-1:2)-paintable: fractional-BK reducibility, NOT ordinary d1'),
    '3fold':   ('b-fold:3', 'paintable',       '(3d-1:3)-paintable: fractional-BK reducibility, NOT ordinary d1'),
}
def import_landon(con, graphdata_dir, commit_ref):
    gs = db.GraphStore(con); out = {}
    for name, (rule, method, note) in LANDON_SETS.items():
        sid = db.source(con, 'rabern-graphdata-' + name, 'dataset',
                        'github.com/landon/landon.github.io/graphdata/borodinkostochka/%s.txt @%s' % (name, commit_ref), note)
        k = 0
        for s, G in landon_bitstrings(os.path.join(graphdata_dir, name + '.txt')):
            gid, _ = gs.get(G); db.add_config(con, gid, rule, 'reducible', method, sid, cert={'bitstring': s}); k += 1
        out[name] = k
    con.commit(); return out

def import_census(con, slug, description, path, centre_degree=9, library=None):
    """Census of neighbourhood graphs X (stored as N[v] = X + apex)."""
    import networkx as nx
    cid = con.execute('INSERT OR IGNORE INTO censuses(slug,description,library) VALUES(?,?,?)', (slug, description, library)).lastrowid
    cid = con.execute('SELECT id FROM censuses WHERE slug=?', (slug,)).fetchone()['id']
    gs = db.GraphStore(con); n = 0
    for s in g6_lines(path):
        X = gr.from_g6(s); G = nx.relabel_nodes(X, {u: u + 1 for u in X}); G.add_edges_from((0, u) for u in range(1, len(X) + 1))
        gid, _ = gs.get(G)
        con.execute('INSERT OR IGNORE INTO census_members(census_id,graph_id,status) VALUES(?,?,?)', (cid, gid, 'survives')); n += 1
    con.commit(); return n

GR2_RE = re.compile(r'c=(\d+) r=(\d+) deg=\(8, 9\): UNSAT after (\d+) iters \((\d+) reducibility kills, (\d+) R2 blocks\).*\((\d+)s\)')
def import_gr2_logs(con, log_dir, code_path, host):
    sha = db.sha_file(code_path) if os.path.exists(code_path) else None; n = 0
    for p in sorted(glob.glob(os.path.join(log_dir, 'gr2_c*_r*.log'))):
        txt = open(p).read(); m = GR2_RE.search(txt)
        c, r = re.search(r'gr2_c(\d+)_r(\d+)', p).groups()
        if m:
            res, summ, secs = 'UNSAT', 'GR2 holds for Z_%s-symmetric graphs on [%s]x Z_%s, degrees 8-9 (some 9), omega<=5: %s iters, %s kills, %s R2 blocks' % (r, c, r, m[3], m[4], m[5]), float(m[6])
        elif '*** GR2 CANDIDATE' in txt: res, summ, secs = 'candidate', 'candidate counterexample reported', None
        else: res, summ, secs = 'budget', 'incomplete (running or stopped)', None
        con.execute('''INSERT INTO runs(slug,script,code_sha,args,library,host,started,seconds,result,summary,artifact)
                       VALUES(?,?,?,?,?,?,?,?,?,?,?) ON CONFLICT(slug) DO UPDATE SET result=excluded.result, summary=excluded.summary, seconds=excluded.seconds''',
                    ('gr2-c%s-r%s' % (c, r), 'gr2orbit.py', sha, '%s %s 100000 89' % (c, r), 'catalogue/d1AT_minimal_6to9.g6', host, None, secs, res, summ, os.path.basename(p)))
        n += 1
    con.commit(); return n

def import_claims(con, path):
    n = 0
    for c in json.load(open(path)):
        con.execute('''INSERT INTO claims(slug,statement,status,depends,proof,files,source,notes) VALUES(?,?,?,?,?,?,?,?)
                       ON CONFLICT(slug) DO UPDATE SET statement=excluded.statement,status=excluded.status,depends=excluded.depends,
                       proof=excluded.proof,files=excluded.files,source=excluded.source,notes=excluded.notes''',
                    (c['slug'], c['statement'], c['status'], json.dumps(c.get('depends', [])), c.get('proof'),
                     json.dumps(c.get('files', [])), c.get('source'), c.get('notes'))); n += 1
    con.commit(); return n
