# Four demands and three choices of path

A choice of path at one demand almost separates it from the others.
The obstruction has to come from **another color board**. This gives
a count in both directions. Every guard needs help three times, and
no guard can help more than three times. Equality is impossible by a
finite check at the shared vertices.

This settles the case left in [§5 of the selector argument](TRIANGLE_SATURATED.md#5-the-two-edges-at-the-boundary)
at every order. It raises the lower bound for a trap with independent
selectors from 46 to **48 triangles**. The proof uses a local computation.
The cut argument and the completeness of the input to the Lean check
are given here.

## 1. The path problem

Use three colors. Each guard has a target color $z$, a demand $d$,
and three ports. Each port gives a path $d m t$ on three distinct
vertices with each of its two edges colored differently from $z$.
The paths may overlap. Count every edge occurrence separately, over
**all** ports of **all** guards. At each vertex each color has at most
two incidences.

On board $z$, erase the edges of color $z$. The demands on this board
are the demands of guards with target $z$. They are distinct, there
are at least four, and the only edges at each are the three first
edges of its own guard. The other guards appear on this board as
background links. Each of their ports gives nothing, one edge, or a
two-edge path, all in the one remaining common color. These are all
the links on the board.

**Theorem.** In any finite such system, on some board one can choose
one port per guard so that the demands are disconnected.

The three boards use the same paths. This hypothesis matters. In
particular the theorem does not allow extra independent sources of
background links. There is no bound on the number of paths or vertices.

Suppose the theorem fails. A cut separating demands must be *blocked*
by some guard, meaning that every port has a crossing edge. Otherwise
choose a port avoiding the cut independently at each guard. Every
vertex has degree at most four on the board, counting all options.
A blocker needs at least three incidences on the inside of the cut.

## 2. A demand guard cannot block another demand's path

Choose a port $d m t$ at guard $g$ on its own board. Put $B=\{m,t\}$
and take the cut around $d$ and $B$. Neither vertex of $B$ is a demand
on this board. Of eight possible incidences at $B$, the chosen path
uses three. Hence there is exactly one blocker. We show it is a
background guard.

Suppose instead that another demand guard $h$ blocks the cut. Every
one of its paths meets $B$. If both non-demand vertices of one such
path lie in $B$, choose it and include the demand of $h$ inside.
At most two incidences remain for any new blocker, a contradiction.
So each path has just one non-demand vertex in $B$.

Let $n$ paths of $h$ have middle vertex outside $B$, say $q_1,\ldots,q_n$.
These paths use one incidence each at $B$ and the others two each.
The number left for all further guards at $B$ is at most

$$8-3-n-2(3-n)=n-1.$$

Thus $1\le n\le3$. For each $i$ include the demand of $h$ and $q_i$
inside, choosing that path at $h$. At most two incidences remain at
$q_i$. If any middle repeated, none would remain there, and the cut
would be clear. So the $q_i$ are distinct. Each new cut needs a blocker
meeting **both** $B$ and $q_i$, with at most $n-1$ incidences at $B$
to cover all $n$ cuts. This rules out $n=1$.

* Suppose $n=3$ and one guard blocks all three cuts. Each of its ports
  missing $B$ must meet all three $q_i$. Such a port is a background
  path on the three vertices, using four incidences there. Two such
  ports would need eight, with only six available. Thus the blocker
  takes both remaining incidences at $B$. Choose the port missing $B$
  and include all three $q_i$. At most two incidences are left in all,
  so the cut is clear.
* Otherwise some guard $k$ with just one incidence at $B$ blocks the
  cuts for $q_1,q_2$, after renumbering. Both its ports missing $B$
  must meet both vertices. This exhausts both vertices, so neither
  can be a middle. Thus $k$ is a background guard and either port is
  an edge $q_1q_2$ or a path $q_1 w q_2$. Choose one, include both
  ends and any middle, and use the path through $q_1$ at $h$.
  A single edge gives a clear cut, as does a path if $n=2$.
  For $n=3$ the only possible blocker is the guard $l$ using the last
  incidence at $B$ to block the cut for $q_3$. It already needs both
  spare incidences at $q_3$. Both choices at $k$ must have middles
  $w,w'$ distinct from $q_3$ and from one another, since a repeated
  middle has no spare incidence. Now both ports of $l$ missing $B$
  have to meet **all three** of $q_3,w,w'$. Each vertex has room for
  two incidences in total. Two paths on those three vertices need eight.

In every enlargement we kept the chosen paths inside. A background
edge cannot meet a demand on this board, so no other demand has been
included inadvertently. This proves the assertion.

## 3. Three paths in each direction

Call the chosen path a *client* of the unique background guard blocking
its cut. Let its last edge have color $b$. The blocker needs three
crossings of a single color at $m,t$. They cannot have color $b$,
since $mt$ already uses two of the four available incidences of that
color. Thus the blocker uses the other active color $x$, meets **both**
vertices, and leaves at most one incidence of $x$ there for the
client's own guard, counting all three of its ports.

We can now count the possible clients of one guard $h$ without building
the rest of the graph.

1. Name its target 2 and its first colors $0,0,1$. The two-use bound
   forces this pattern up to renaming. List the last colors $i,j,k$
   in $\{0,1\}$ with $i\le j$. Partition the six middle and tip
   positions in order of first appearance, keeping the demand separate.
   Discard loops and capacity violations. For each path of $h$ with
   last color $b$, also discard the shape if $h$ itself uses more than
   one incidence of color $1-b$ across that path's middle and tip.
   This gives 29 shapes.
2. For each $x=0,1$ try every ordered pair $m,t$ of distinct vertices
   of the shape, including its demand. Each port of $h$ must have an
   $x$-edge crossing $\{m,t\}$. The client has target $1-x$, last
   color 2, and first color 2 or $x$. Indeed the two boards share only
   color $x$, and the client's demand cannot meet a background edge.
3. Charge the client one first-color incidence at $m$ and one incidence
   of color 2 at each of $m,t$. Ignore its demand. At the demand of
   $h$ reserve both slots of colors 0 and 1, since no other guard
   can use either color there. Test multisets of four clients against
   the remaining capacity. **None fits.**

Every guard sends out three paths. Since every path has a blocker and
no guard receives four paths, every guard receives exactly three.
The same test with multisets of three gives the following numbers of
profiles (a shape and its three clients).

| Last colors | 000 | 001 | 010 | 011 | 110 | 111 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Profiles | 40 | 0 | 0 | 0 | 4 | 6 |

## 4. A check at a single vertex

At a vertex of a profile record the roles supplied by its three paths
and those requested by its three clients. A role specifies middle or
tip, target color, first color and last color. Charge only the supplied
roles and the reservation at a demand. A request will be paid for by
its supplier.

At any actual vertex the two multisets of roles must agree when summed
over all guards there. Indeed, each path has one blocker and both its
middle and tip occur in that blocker's shape. There are at most six
records at the vertex, since each supplies at least one incidence.
The reservation at a demand is legitimate even across boards. Two
demands on different boards cannot coincide, since both would use
their common active color there.

Take one record of a proposed profile. Can we add at most five more
records, allowing all six renamings of colors and repetitions, to
balance the roles without exceeding two uses per color? Choose any
unbalanced role and try every record contributing to its deficient
side. Any solution can be ordered this way. Stop on balance or excess
capacity. This even allows different guards to supply the two ends of
a requested path.

Discard a profile if any vertex has no completion. All actual profiles
survive each round, since their records complete one another.

| Starting profiles | Distinct records | With a completion | Remaining profiles |
| ---: | ---: | ---: | ---: |
| 50 | 222 | 102 | 6 |
| 6 | 54 | 24 | 0 |

This contradiction proves the theorem.

## 5. Consequence for independent selectors

Write $s,v,p$ for the numbers of selectors, stationary triangles and
retained rows. By [the earlier count](TRIANGLE_SATURATED.md#4-counting-all-three-colors),
$s\ge15$, $p\ge90$, $p\le6s$ and $2p+3\le6v$.

Suppose $s\le16$ and $p\le92$. Each terminal guard has six uses,
since five would force at least 93 rows. Its sixth color must be the
terminal color. Otherwise the sixth color as target gives another
clean port and forces a thirteenth full nonterminal guard, giving at
least 96 rows. The three terminal guards and twelve full nonterminal
guards account for 90 rows. Any extra selector has at most two uses,
so we can always choose an unused port.

For each target delete the two terminal guards as in
[§2](TRIANGLE_SATURATED.md#2-moving-the-demands) and choose the inactive
port of the third. The same twelve nonterminal guards remain on all
three boards. Exactly four can guard demands on each board. The
[split-port argument](TRIANGLE_SATURATED.md#5-the-two-edges-at-the-boundary)
therefore applies unchanged. All ports of each guard are paths on
its own board and the other two boards simply erase edges by color.
This is precisely the impossible system of §1.

Thus $s=15$ is impossible, $s=16$ requires $p\ge93$ and $v\ge32$,
and $s\ge17$ already gives $s+v\ge17+31$. In all cases a trap
requires at least 48 triangles. An extra selector with three uses
can meet all three ports. [The three-use argument](TRIANGLE_SLACK.md)
now deals with this case and raises the bound to 49 triangles.

## 6. Verification and scope

[triangle_channels.py](../research/blockers/triangle_channels.py) implements
§§3–4 using Python's standard library. [channel_tables.py](../research/blockers/channel_tables.py)
generates the finite input of [TripleChannels.lean](../proofs/bk9-core/TripleChannels.lean).
Run from the repository root.

    python3 research/blockers/triangle_channels.py
    python3 research/blockers/channel_tables.py > /tmp/channels.generated
    sed -n '/^-- BEGIN GENERATED$/,/^-- END GENERATED$/p' proofs/bk9-core/TripleChannels.lean |
      sed '1d;$d' | diff -u /tmp/channels.generated -
    cd proofs/bk9-core
    lake env bash -c '
      set -eu
      work=$(mktemp -d)
      export LEAN_PATH="$work:$LEAN_PATH"
      for f in TripleSaturated TriplePathCut TripleChannels; do
        lean -DwarningAsError=true -o "$work/$f.olean" "$f.lean"
      done'

[TriplePathCut.lean](../proofs/bk9-core/TriplePathCut.lean) works directly
on the earlier labeled board. `PathPort.unique_blocker` proves existence
and uniqueness at the first cut. Given that the blocker is monochromatic,
`PathPort.opposite` proves the opposite-color rule, contact with both
vertices and the one remaining incidence bound.

Lean checks the four-client exclusion on the supplied rooms, the
equality count, and the rejection of the profiles. For the latter it
suffices to certify one failed record for each discarded profile.
The checker uses base 8 for the 21 vertex-color slots of a room,
base 16 for the three loads at a vertex and base 64 for each role.
No addition to a feasible prefix can carry between digits. The
finite proofs use kernel reduction.

The theorem `TripleChannels.impossible` takes `Data` as input. In
particular, table membership, the correspondence between capacity
and client extensions, and the existence of the local completions for
real vertices are hypotheses. The cut enlargements in §2 that force a background
blocker, the generation and completeness of the tables, and the
interpretation of records in §4 remain outside Lean. The theorem `size` checks the final arithmetic in §5.
