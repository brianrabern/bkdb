# Returning along a branch

**Theorem.** Suppose a finite system of triangles and rows has one
rainbow row $r$. Each row reads one port on each of three different triangles.
Every port is used at most twice, counting $r$.
The triangles are divided into stationary triangles and selectors.
The three triangles of $r$ are stationary. Every other row has two
agreeing stationary entries and one selector entry. Then component
exchanges repair $r$ while keeping all other rows good throughout.

This settles the [independent selector case](TRIANGLE_FREEDOM.md)
at every order. The proof uses the [two turns at a neighbor](TRIANGLE_CASCADE.md),
with one change. **When a vertex turns, its selector may turn with it.**
This lets us pass a single contact with an earlier selector. Two
contacts can still matter, but then the degree bound gives us a choice
of turns at the end of the branch.

[Counting forbidden turns](TRIANGLE_BOUNDARY.md) now allows stationary
third entries as well, subject to a bound on the mixed rows and the
terminals they mark. Conjecture 12.1 remains open.

## 1. The forest

Regard each retained row as an edge between its stationary triangles.
Its color is their common color. Its label and port are those of its
selector entry. Edges keep their identities. At each vertex there
are at most two incidences of each color. The defect uses one of these
at each terminal. Initially we may permute the selectors arbitrarily,
since the stationary pairs agree.

A turn interchanges two colors. Several turns fixing the same color
may be done together provided the resulting retained rows are good.
Indeed in a row with a unique occurrence of the fixed color the other
two entries must agree both before and after. Hence they turn together
or neither turns. The chosen set is a union of components, which may be
turned one at a time. We omit $r$ in forming the components.

Assume no repair is possible. At a terminal the occurrence in $r$
is its *incoming* occurrence. Elsewhere we will specify an incoming
edge. Call a vertex an owner of a guard $G$ if its five other edges
have the following pattern, up to renaming colors and selector ports.

| Incoming color | Single port of $G$ | First doubled port | Second doubled port |
| --- | --- | --- | --- |
| 0 | 0 | 1, 2 | 1, 2 |

These are all the other edges at the owner. There may be a sixth
edge of $G$ elsewhere, on its single port. We call the indicated
0 edge the *single edge*, whether or not this sixth edge exists.

The three terminals are owners with distinct guards by
[the singleton cut](TRIANGLE_CASCADE.md#1-four-rows-at-a-terminal).
Briefly, to prevent changing 0 to 1, a guard must use all three ports
on edges of colors 0 and 1, necessarily one 0 and two 1s. Changing
0 to 2 gives the same guard by the unique 0. Two terminals sharing
a guard would share at least four edges. For incoming colors 0 and 1
these would include both 2 edges, identifying the doubled ports.
The shared 0 would then need a single port at one end and a doubled
port at the other.

Take a largest forest of owners rooted at the three terminals.
Require distinct guards, and require each nonroot to receive its
incoming edge from a doubled port of its parent. Every edge from
a doubled port to another owner in the forest is a tree edge, since
the other owner has only its incoming occurrence outside its own guard.
For the same reason a sixth edge of a guard misses the forest.

For an outside vertex $D$ let $d(D)$ count the edges to it from
doubled ports of owners and $s(D)$ the single edges to it. With $n$
owners there are $4n$ doubled edges, precisely $n-3$ of them internal,
and only $n$ single edges. Thus some outside $D$ satisfies

$$d(D)>3s(D).$$

Take a doubled edge $a=TD$ with $T$ of **minimum depth** among its
possible parents in the forest. No strict ancestor of $T$ has a
doubled edge to $D$.

## 2. Returning to the root

We seek turns at $D$ and $T$ changing the incoming color at $T$.
At each strict ancestor $P$ of $T$, turn the incoming color into
the original color of the edge to the next vertex on the branch.
The root then agrees with another terminal of $r$.

Work from $D$ back to the root, **combining each maximal run of
turns fixing the same color**. We need only check the rows at the
ends of these runs. Each owner has its own guard, so we may prepare
the guards separately. All color names in the following check are
local to $P$.

Write the turn at $P$ as $0\to1$, fixing 2. Put 2 on the doubled
port of the branch edge. If the child turns 1 to 0 it moves with
$P$. If it turns 1 to 2 it moves earlier. In either case the branch
row stays good. The paired 2 edge keeps a 2 at $P$. The unused
doubled port can have either 0 or 1 before and after the turn,
since neither edge on it meets $D$ or another moving vertex.
Thus the single port can have either color too. We may interchange
0 and 1 on the guard at the same time as $P$ turns.

Only the single edge and the possible sixth edge can meet $D$.
Let $z$ be the color fixed by the turn at $D$ in these coordinates.

* If only the sixth edge meets $D$, keep a color different from
  $z$ on the single port. If neither meets $D$, either color works.
* If only the single edge meets $D$, put 0 on the port before
  the turn at $P$ and 1 after. The selector always agrees with $P$.
* If both meet $D$, at most one turn is lost. For $z=0$ keep 1
  on the port. For $z=2$ keep 0. Only $z=1$ might fail.

These checks include a turn at $D$ in the same run as $P$. A choice
on a strict ancestor's guard overrides any provisional choice in a
local trial at $D$. The preceding check accounts for every row of
that guard. No such guard occurs among the five outgoing edges at $T$.

## 3. When an ancestor meets the end twice

Suppose both edges on the single port of a strict ancestor meet $D$.
Now $s(D)\ge1$, so $d(D)\ge4$. These four edges and the two already
specified exhaust the six places at $D$. In particular there is
just one such ancestor. Its guard meets $D$ only on its single port
by minimum depth. Every other guard meets $D$ only on doubled ports.
Thus every label has a port missing $D$, and the single port of
the guard $G$ at $T$ misses $D$.

Rename colors at $T$ so that its incoming color is 0. Every guard
other than $G$ can put the color fixed at $D$ on a port missing $D$,
subject to the preparations in §2.

For any color $b$ of a doubled edge from $T$ to $D$, turn 0 and
$b$ together at $T,D$. Put the third color on that edge's port.
Its mate is inactive and all other ports of $G$ avoid the fixed
color. If both 1 and 2 occur between $T,D$, we have two choices
and the ancestor forbids at most one.

Otherwise all edges of $G$ at $D$ have the same color, say 1.
We already have the simultaneous turn fixing 2. Here is a second
choice, even if **both** 1 edges join $T$ to $D$. Call the port
of $a$ the first doubled port.

| Stage | Single port | First doubled port | Second doubled port |
| --- | --- | --- | --- |
| Initially and after turning 1 to 2 at $D$ | 0 | 2 | 1 |
| After turning 0 to 1 at $T$ | 1 | 2 | 0 |

The second turn includes $G$. Before it, every 1 edge to $D$ has
selector color 1 or 2. After it the stationary entry at $T$ is 0
on both original 1 edges. The second doubled port now agrees with
that 0, and on the first port $D$ agrees with the selector. The
original 2 edges miss $D$ and the single edge misses $D$. Again
two different fixed colors at $D$ are available. This gives a repair.

## 4. When every turn lifts

We may therefore assume that §2 allows any turn at $D$. Use the
[two local trials](TRIANGLE_CASCADE.md#2-two-ways-to-turn-the-neighbor)
at $T,D$, omitting the incoming occurrence at $T$. The return
along the branch handles that occurrence. Here are the details.

Normalize $a$ to color 1 on port 1, with incoming color 0 and
single port 0 at $T$. Put 2 on port 1. Failure of the simultaneous
swap of 0 and 1 requires a label $H\ne G$ covering all its ports
at $D$ with colors 0 and 1. The only possible colors are $0,0,1$,
since $a$ already uses one 1. In particular no other 1 edge of
$G$ meets $D$.

Now turn 1 to 2 at $D$, then 0 to 1 at $T$. We can put 0 at port
0 or 2 of $G$ so the first turn is safe. Otherwise both ports meet
$D$ on 2 edges. The one on port 2 joins $T$ to $D$. The simultaneous
trial swapping 0 and 2 on that edge would need yet another 2 at
$D$ outside $G$. This is impossible. Put 1 on the remaining port.
On $a$ the entries are $(1,1,2),(1,2,2),(0,2,2)$. The other 1 edge
misses $D$, and the 2 edges do not change at $T$. So the turn at
$T$ is safe too.

Failure requires a label other than $G$ covering all three ports at
$D$ with $1,2,2$. The unique remaining 1 forces the same $H$ as
before. Hence $D$ is an owner with incoming edge $a$. If $H$ is
fresh, adding $D$ contradicts maximality.

## 5. A repeated guard

Suppose $H$ already belongs to $U$ in the forest. The five edges
of $H$ at $U$ and the five at $D$ share at least four edges.
Two fill one port internally. We can turn $U,D$ together by either
transposition changing the incoming color at $U$. Put its fixed
color on this internal port.

Return along the path from $U$ to its root. The only edge at $D$
outside $H$ is $a=TD$. If $T$ is off this path, avoid the port
of $a$ when placing the fixed color on $G$. Otherwise $T$ is a
strict ancestor of $U$. In its coordinates let $T$ turn 0 to 1
fixing 2. Put 2 on the branch port as usual, 0 on the unused doubled
port and 1 on the single port. Choose the joint turn at $U,D$
fixing **1 or 2**, whichever changes the incoming color at $U$.

If $a$ is on the branch port, it is the paired 2 edge, safe
because $T$ keeps 2. On the other doubled port the selector is 0.
An original 1 there stays 1 or becomes 0 at $D$, and an original
2 stays 2 or becomes 0. The row is good both before and after
$T$ turns. No other ancestor meets $D$. Thus a repeated guard also
gives a repair, completing the proof.

## Verification boundary

[TripleReturn.lean](../proofs/bk9-core/TripleReturn.lean) imports
[TripleCascade.lean](../proofs/bk9-core/TripleCascade.lean).
It uses finite incidence data and three-color permutations. No search
through systems of bounded order enters the argument.

* `Forest.pressure` finds $D$ and a minimum-depth doubled edge.
  `earlier`, `link` and `other_port` check the ancestor choices.
* `Tip.packed` proves the six-place argument. `Exit.flexible` checks
  the turns, including the simultaneous change of the last guard.
  `Tip.advance` gives a local exit with compatible ancestor choices
  or the five-edge pattern, including the ports.
* `Tip.shared` and `sibling` check the internal port and the extra
  choice needed in §5. `step` gives the alternatives for a finite
  forest. `iteration` proves existence of a repair certificate for
  a nonempty extension-closed family of normalized stages.
* `Schedule.runs` proves that checking the boundaries of the runs
  suffices for a sequence of simultaneous exchanges. `Schedule.closed`
  checks the constraint on links.

To instantiate a stage, take its index set to be the forest vertices.
For each shortest exit, use the five outgoing rows for the flag at
$T$ and all incidences at $D$ for the other flag. The incoming edge
of $T$ is treated on the preceding link. Earlier indices are the strict
ancestors, with their colors renamed as in §2. Inserting the fresh
pattern from §4 preserves the forest conditions. The translation to
these stages, including the terminal initialization and extension,
and the assembly of the local certificates into exchanges on the
original system are paper arguments. The theorem at the top is
therefore not yet an end-to-end Lean theorem.

    cd proofs/bk9-core
    lake env bash -c '
      set -eu
      work=$(mktemp -d)
      export LEAN_PATH="$work:$LEAN_PATH"
      lean -DwarningAsError=true -o "$work/TripleCascade.olean" TripleCascade.lean
      lean -DwarningAsError=true TripleReturn.lean'
