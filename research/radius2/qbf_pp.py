# Build QDIMACS for: exists graph in class (orbit vars) satisfying base constraints,
#                    forall Y (one 0/1 per (block,value)), exists Tseitin z:  Y misses a block OR Y has 2 in a block OR Y spans a cross edge.
import sys, os, json, itertools
class Rec:
    def __init__(self): self.cls=[]
    def add_clause(self,c): self.cls.append(list(c))
    def solve(self,*a,**k): raise SystemExit
src=open('orbit_pp.py').read()
cut=src.index("def build(mod):")
head=src[:cut].replace("S=Cadical153()","S=Rec()")
g={'Rec':Rec,'__name__':'qbfbuild'}
sys.argv=['x']+os.environ.get('QARGS','5 5 2 4 1 3 1').split()
exec(head,g)
S=g['S']; pool=g['pool']; orb=g['orb']; L=g['L']; m=g['m']; k=g['k']; V=g['V']
# learned clauses from the CEGAR state (transversal blocks + K6 blocks): valid facts
st=os.environ.get('STATE')
learned=0
if st and os.path.exists(st):
    inv={tuple(map(tuple,kk)):v for kk,v in orb.items()}
    for cl in json.load(open(st)):
        S.add_clause([(1 if sg>0 else -1)*orb[tuple(map(tuple,cp))] for sg,cp in cl]); learned+=1
outer_max=pool.top
Y={v:outer_max+1+i for i,v in enumerate(V)}
nxt=outer_max+len(V)+1
inner=[]; big=[]
def new():
    global nxt; z=nxt; nxt+=1; inner.append(z); return z
for B in range(m):
    p=new(); big.append(p)
    for a in range(k): S.add_clause([-p,-Y[(B,a)]])
    for a,a2 in itertools.combinations(range(k),2):
        q=new(); big.append(q); S.add_clause([-q,Y[(B,a)]]); S.add_clause([-q,Y[(B,a2)]])
for u,v in itertools.combinations(V,2):
    if u[0]==v[0]: continue
    r=new(); big.append(r); S.add_clause([-r,L(u,v)]); S.add_clause([-r,Y[u]]); S.add_clause([-r,Y[v]])
S.add_clause(big)
nv=nxt-1
with open(sys.argv_out if hasattr(sys,'argv_out') else os.environ.get('OUT','pp7.qdimacs'),'w') as f:
    f.write(f"p cnf {nv} {len(S.cls)}\n")
    f.write("e "+" ".join(map(str,range(1,outer_max+1)))+" 0\n")
    f.write("a "+" ".join(str(Y[v]) for v in V)+" 0\n")
    f.write("e "+" ".join(map(str,inner))+" 0\n")
    for c in S.cls: f.write(" ".join(map(str,c))+" 0\n")
print(f"vars {nv} (outer {outer_max}, universal {len(V)}, inner {len(inner)}), clauses {len(S.cls)}, learned included {learned}")
