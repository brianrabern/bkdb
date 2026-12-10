-- BK database schema v1.  One row per object; everything else references ids.
PRAGMA foreign_keys = ON;

CREATE TABLE IF NOT EXISTS sources (
  id      INTEGER PRIMARY KEY,
  slug    TEXT UNIQUE NOT NULL,        -- e.g. 'ours-at-enum', 'rabern-graphdata-offline'
  kind    TEXT NOT NULL,               -- 'computation' | 'paper' | 'dataset' | 'hand-proof'
  ref     TEXT,                        -- URL / arXiv id / repo path@commit
  notes   TEXT
);

-- Graphs up to isomorphism.  key = canonical graph6 when nauty is available, else WL hash (iso-checked in bucket).
CREATE TABLE IF NOT EXISTS graphs (
  id      INTEGER PRIMARY KEY,
  g6      TEXT NOT NULL,               -- representative labelling (the one certificates refer to)
  ckey    TEXT NOT NULL,               -- canonical key (bucket)
  n       INTEGER NOT NULL,
  m       INTEGER NOT NULL,
  degseq  TEXT NOT NULL                -- sorted, comma-separated
);
CREATE INDEX IF NOT EXISTS graphs_ckey ON graphs(ckey);

-- A configuration = graph + list-size rule + verdict + certificate.
CREATE TABLE IF NOT EXISTS configs (
  id        INTEGER PRIMARY KEY,
  graph_id  INTEGER NOT NULL REFERENCES graphs(id),
  rule      TEXT NOT NULL,             -- 'd-1' (all vertices high, BK d1) | 'b-fold:2' etc | 'custom' (see lists)
  lists     TEXT,                      -- JSON per-vertex list sizes when rule='custom'
  verdict   TEXT NOT NULL,             -- 'reducible' | 'not-reducible'
  method    TEXT NOT NULL,             -- 'AT' | 'exact-choosable' | 'paintable' | 'published' | 'bad-assignment'
  cert      TEXT,                      -- JSON: AT exponent vector, or bad list assignment, or citation
  minimal   INTEGER,                   -- 1 if no proper induced subgraph is a reducible config (same rule), NULL unknown
  source_id INTEGER NOT NULL REFERENCES sources(id),
  verified  TEXT,                      -- JSON list of {checker, version, at} entries that independently confirmed it
  UNIQUE(graph_id, rule, verdict, method, source_id)
);

-- A census = a set of candidate local structures tested against a library version.
CREATE TABLE IF NOT EXISTS censuses (
  id          INTEGER PRIMARY KEY,
  slug        TEXT UNIQUE NOT NULL,    -- e.g. 'deg9-nbhd-omega5-v2'
  description TEXT NOT NULL,
  library     TEXT,                    -- library fingerprint used (sha of config id list)
  run_id      INTEGER REFERENCES runs(id)
);
CREATE TABLE IF NOT EXISTS census_members (
  census_id  INTEGER NOT NULL REFERENCES censuses(id),
  graph_id   INTEGER NOT NULL REFERENCES graphs(id),
  status     TEXT NOT NULL,            -- 'survives' | 'killed'
  killed_by  INTEGER REFERENCES configs(id),
  PRIMARY KEY(census_id, graph_id)
);

-- Every computation that produced a result.
CREATE TABLE IF NOT EXISTS runs (
  id        INTEGER PRIMARY KEY,
  slug      TEXT UNIQUE NOT NULL,
  script    TEXT NOT NULL,
  code_sha  TEXT,                      -- sha256 of the script file
  args      TEXT,
  library   TEXT,
  host      TEXT,
  started   TEXT,
  seconds   REAL,
  result    TEXT NOT NULL,             -- 'UNSAT' | 'SAT' | 'budget' | 'candidate' | 'done'
  summary   TEXT,
  artifact  TEXT                       -- path to log / state file
);

-- Claims ledger: what we believe, why, and what it rests on.
CREATE TABLE IF NOT EXISTS claims (
  id        INTEGER PRIMARY KEY,
  slug      TEXT UNIQUE NOT NULL,
  statement TEXT NOT NULL,
  status    TEXT NOT NULL,             -- 'proved' | 'argued' | 'computed' | 'argued+computed' | 'computer-verified' | 'partial' | 'open' | 'dead-end' | 'evidence' | 'conjecture' | 'unsourced' | 'retracted' | 'known'
  depends   TEXT,                      -- JSON list of claim slugs / run slugs / census slugs
  proof     TEXT,                      -- short proof or pointer
  files     TEXT,                      -- JSON list of repo paths (docs, code, logs) that support the claim
  source    TEXT,
  notes     TEXT
);

-- Attempts that did not settle a question (budget exhausted), so jobs can resume and escalate.
CREATE TABLE IF NOT EXISTS attempts (
  graph_id  INTEGER NOT NULL REFERENCES graphs(id),
  rule      TEXT NOT NULL,
  method    TEXT NOT NULL,
  budget    INTEGER NOT NULL,
  outcome   TEXT NOT NULL,               -- 'choosable' | 'not' | 'budget'
  seconds   REAL,
  at        TEXT,
  PRIMARY KEY (graph_id, rule, method, budget)
);
