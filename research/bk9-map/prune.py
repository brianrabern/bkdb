"""Build a pruned copy of proofs/bk9 that keeps only what the three final statements need.

Inputs: ranges.txt (printed by the Konigsberg workflow "ranges for pruning the external BK9 proof":
  R <i> <used> <kind> <module> <first line> <last line> <name>   one line per declaration with a source range
  E <i> <j ...>                                                 declarations it depends on
  K <j ...>                                                     declarations needed by constants without a range)
and the source tree.  Output: a new tree.  Nothing is proved here; the Lean build decides.

Safety rules.  A declaration is deleted only if (a) no final statement depends on it, (b) none of its
short names occurs as an identifier anywhere in the text that is kept (this covers `simp [foo]`
arguments and similar references that leave no trace in a proof term), (c) it is not an instance and
carries no attribute.  Keeping a declaration keeps everything it depends on.
Usage: python3 prune.py <src proofs/bk9> <dst> [extra names to keep ...]
"""
import collections, os, re, shutil, sys

here = os.path.dirname(os.path.abspath(__file__))
src, dst = sys.argv[1], sys.argv[2]
extra_keep = set(sys.argv[3:])
R, E, forced = {}, {}, []
for line in open(os.path.join(here, "ranges.txt")):
    p = line.split()
    if p[0] == "R":
        R[int(p[1])] = dict(used=p[2] == "1", kind=p[3], mod=p[4], a=int(p[5]), b=int(p[6]), name=p[7])
    elif p[0] == "E":
        E[int(p[1])] = [int(x) for x in p[2:]]
    elif p[0] == "K":
        forced = [int(x) for x in p[1:]]

def path_of(mod):
    return "BorodinKostochka.lean" if mod == "BorodinKostochka" else os.path.join("Proof", *mod.split(".")) + ".lean"

mods = sorted({r["mod"] for r in R.values()})
text = {m: open(os.path.join(src, path_of(m))).read().split("\n") for m in mods}

# items: outermost ranges per module
items, item_of = [], {}
for m in mods:
    ids = sorted((i for i in R if R[i]["mod"] == m), key=lambda i: (R[i]["a"], -R[i]["b"]))
    cur = None
    for i in ids:
        if cur is not None and R[i]["a"] <= items[cur]["b"]:
            items[cur]["b"] = max(items[cur]["b"], R[i]["b"])
            items[cur]["ids"].append(i)
        else:
            items.append(dict(mod=m, a=R[i]["a"], b=R[i]["b"], ids=[i]))
            cur = len(items) - 1
        item_of[i] = cur

tok = re.compile(r"[^\W\d][\w'!?]*")
def strip_comments(t):
    t = re.sub(r"/-.*?-/", " ", t, flags=re.S)
    return re.sub(r"--.*", " ", t)
def tokens(lines):
    return set(tok.findall(strip_comments("\n".join(lines))))

def short(name):
    return name.split(".")[-1]

for k, it in enumerate(items):
    lines = text[it["mod"]][it["a"] - 1: it["b"]]
    it["tokens"] = tokens(lines)
    it["names"] = {short(R[i]["name"]) for i in it["ids"]}
    it["used"] = any(R[i]["used"] for i in it["ids"])
    it["deps"] = {item_of[j] for i in it["ids"] for j in E.get(i, [])} - {k}
    head = "\n".join(lines)
    body = re.sub(r"/--.*?-/", "", head, flags=re.S).lstrip()
    it["attr"] = body.startswith("@[")
    # notation, macros and the like generate helper declarations that no term refers to: never delete
    it["syntax"] = re.match(r"((local|scoped|private)\s+)*(notation|macro|syntax|infix|infixl|infixr|prefix|postfix|elab|macro_rules|elab_rules|declare_syntax_cat|initialize)\b", body) is not None
    it["inst"] = re.match(r"(@\[[^\]]*\]\s*)?((private|protected|noncomputable|scoped|local)\s+)*instance\b", body) is not None
    # prefix lines "omit ... in" etc. directly above the declaration
    a = it["a"]
    pre = a
    ok = True
    while pre - 2 >= 0 and re.search(r"\bin\s*$", text[it["mod"]][pre - 2]):
        if re.match(r"\s*(omit|include|open|set_option|variable|unseal)\b", text[it["mod"]][pre - 2]):
            pre -= 1
        else:
            ok = False
            break
    it["pre"], it["prefix_ok"] = pre, ok

# Which unused declarations may go.
#  * A module none of whose declarations is needed is removed whole.
#  * In the other modules every unneeded standalone theorem is deleted, unless it carries an attribute
#    or is listed on the command line (names the Lean build reported missing on an earlier attempt).
#  * An unneeded definition or structure is deleted only if none of its names occurs anywhere in the
#    text that is kept; definitions can be referred to without leaving a trace in a term.
keep = set()
def add(k):
    stack = [k]
    while stack:
        x = stack.pop()
        if x in keep:
            continue
        keep.add(x)
        stack.extend(items[x]["deps"])

why = collections.Counter()
for k, it in enumerate(items):
    it["theorem"] = len(it["ids"]) == 1 and R[it["ids"][0]]["kind"] == "T"
    if it["used"]:
        add(k)
for j in forced:
    add(item_of[j])
for k, it in enumerate(items):
    if k not in keep and any(R[i]["name"] in extra_keep or short(R[i]["name"]) in extra_keep or it["mod"] in extra_keep for i in it["ids"]):
        why["listed after a failed build"] += 1
        add(k)
base = len(keep)
changed = True
while changed:
    changed = False
    live_mods = {items[k]["mod"] for k in keep}
    outside = {}
    for m in live_mods:
        mask = [True] * len(text[m])
        for it in items:
            if it["mod"] == m:
                for l in range(it["a"] - 1, it["b"]):
                    mask[l] = False
        outside[m] = tokens([t for t, kp in zip(text[m], mask) if kp])
    seen_tokens = set().union(*outside.values())
    for k in keep:
        seen_tokens |= items[k]["tokens"]
    for k, it in enumerate(items):
        if k in keep or it["mod"] not in live_mods:
            continue
        if it["theorem"]:
            if it["attr"] or not it["prefix_ok"]:
                why["theorem with an attribute or unusual prefix"] += 1
                add(k); changed = True
        elif it["syntax"]:
            why["notation or macro in a module that stays"] += 1
            add(k); changed = True
        elif it["inst"] or it["attr"] or (it["names"] & seen_tokens):
            why["definition whose name occurs in kept text"] += 1
            add(k); changed = True

dele = [k for k in range(len(items)) if k not in keep]
nthm = lambda ks: sum(1 for k in ks for i in items[k]["ids"] if R[i]["kind"] == "T")
print("items", len(items), "| needed by the final statements", base, "| kept for safety", len(keep) - base, dict(why))
print("deleted items", len(dele), "| theorems deleted", nthm(dele), "| theorems kept", nthm(keep))

# write the tree
all_files = []
for root, _, fs in os.walk(src):
    for f in fs:
        if f.endswith(".lean"):
            all_files.append(os.path.relpath(os.path.join(root, f), src))
mod_of_path = {path_of(m): m for m in mods}
new_text, live = {}, {}
for rel in all_files:
    lines = open(os.path.join(src, rel)).read().split("\n")
    m = mod_of_path.get(rel)
    if m is not None:
        drop = set()
        for k in dele:
            it = items[k]
            if it["mod"] == m:
                drop.update(range(it["pre"] - 1, it["b"]))
        lines = [t for n, t in enumerate(lines) if n not in drop]
        live[rel] = any(items[k]["mod"] == m for k in keep) or m in extra_keep
    else:
        live[rel] = False
    out, blank = [], 0
    for t in lines:
        blank = blank + 1 if t.strip() == "" else 0
        if blank <= 2:
            out.append(t)
    new_text[rel] = out

glob = re.compile(r"^\s*(macro|syntax|notation|infix|infixl|infixr|prefix|postfix|elab|initialize|declare_syntax_cat|macro_rules|elab_rules|attribute|export|instance)\b")
def modname(rel):
    return rel[len("Proof/"):-len(".lean")].replace("/", ".") if rel.startswith("Proof/") else rel[:-len(".lean")]
removable = {rel for rel in all_files if rel.startswith("Proof/") and not live.get(rel, False)}
imports = {rel: [t.split()[1] for t in new_text[rel] if t.startswith("import ")] for rel in all_files}
rel_of_mod = {modname(rel): rel for rel in all_files}
def flat(mod, seen):
    """imports to use in place of `mod` if it is removed"""
    rel = rel_of_mod.get(mod)
    if rel is None or rel not in removable:
        return [mod]
    out = []
    for i in imports[rel]:
        if i not in seen:
            seen.add(i)
            out += flat(i, seen)
    return out

if os.path.exists(dst):
    shutil.rmtree(dst)
kept_lines = total_lines = 0
roots = []
for rel in all_files:
    total_lines += len(open(os.path.join(src, rel)).read().split("\n"))
    if rel in removable or rel == "Audit.lean":
        continue
    lines, done, seen = [], False, set()
    for t in new_text[rel]:
        if t.startswith("import "):
            for i in flat(t.split()[1], seen):
                if "import " + i not in lines:
                    lines.append("import " + i)
        else:
            lines.append(t)
    os.makedirs(os.path.dirname(os.path.join(dst, rel)) or dst, exist_ok=True)
    open(os.path.join(dst, rel), "w").write("\n".join(lines))
    kept_lines += len(lines)
    if rel.startswith("Proof/"):
        roots.append(modname(rel))
lake = open(os.path.join(src, "lakefile.toml")).read()
lake = re.sub(r"roots = \[.*?\]", "roots = [\n" + ",\n".join('  "%s"' % r for r in sorted(roots)) + "\n]", lake, flags=re.S)
open(os.path.join(dst, "lakefile.toml"), "w").write(lake)
for f in ("lake-manifest.json", "lean-toolchain"):
    shutil.copy(os.path.join(src, f), os.path.join(dst, f))
print("modules", len(all_files) - 1, "->", len(roots) + 1, "| lines", total_lines, "->", kept_lines)
