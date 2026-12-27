# Three mixed rows marking two terminals

Consider the [stationary row problem](TRIANGLE_BOUNDARY.md) with three
mixed stationary rows marking exactly two terminals. There is no bound
on the number of triangles or of monochromatic stationary rows.

**Theorem.** Component exchanges repair the defect at every finite
order while keeping all retained rows good throughout.

Assume there is a trap and take a largest owner tree rooted
at the unmarked terminal.

The starting point is the [four-owner bound](TRIANGLE_GROUPS.md#5-two-marked-terminals).
The new observation is that a terminal marked by just one row cannot
take **any** doubled edge, even from an owner deep in the tree.
This eliminates three and four owners by counting. For two owners
a finite count of the seven outgoing doubles leaves one placement
of two parallel rows. Their ends turn together. With only the root
left, we make all other selectors move as copies of a single
auxiliary selector. A finite check then finishes the proof.

As in the earlier arguments a selector row is an edge joining its
two agreeing stationary triangles. Its label and port belong to the
selector, its color to the agreeing pair. A mixed stationary row
$c,c,b$ puts a real mark of color $b$ at each of its agreeing ends.
Write $d$ for the number of doubles arriving from the tree, counting
edges with multiplicity. We use [Clear and Direct](TRIANGLE_BOUNDARY.md#2-two-tests-with-a-prescribed-fixed-color)
and the [mark and receipt rules](TRIANGLE_TWO_ROWS.md#2-paying-for-the-excess-over-the-marks).

## 1. A second turn at a marked terminal

Let $T$ have just one real mark. Rename its defect color 1 and its
assigned row $2,2,0$. By the [leaf argument](TRIANGLE_GROUPS.md#2-three-marked-terminals),
the other four places are edges on one guard with colors $1,2$ on
one port and a 0 on each remaining port. This argument only needs
one row marking $T$. The spare 2 could have been a singleton in a
different stationary row, which the two local turns would preserve.

If any of these edges is doubled, this guard belongs to an owner
$U$. The common port must be the single port. Otherwise a doubled
port with both 1 and 2 would force incoming color 0 and leave
two 0 contacts on different ports, impossible. Hence both 0s are
doubles and the incoming color is 1 or 2.

Incoming color 2 would allow $U,T$ to turn together fixing 1.
There are no contacts at $T$ with earlier guards, so the return
works, keeping the defect color at $T$. Thus $U$ reads 1. Its
original single edge goes to $T$ and its sixth edge meets $T$ in
color 2.

**Turn $U,T$ together fixing 2.** Put 0 on the single port,
2 on one doubled port and 1 on the other. Both 0 edges are
internal. Their mates at $U$ keep color 2. The original single
edge is internal, the sixth edge stays equal and the stationary
pair stays equal. Return along the branch in the
[usual way](TRIANGLE_RETURN.md#2-returning-to-the-root). Nothing
else moving on the branch can affect the stationary row.

The root and $T$ have now both changed their defect colors. If the
defect remains rainbow, the two colors have merely exchanged places.
**Turn $T$ again, fixing 1.** Its original 0 edges keep their new
color 1. Its original 1 edge and its 2 edge see 0 on the single
port, agreeing respectively with the owner and the new color at
$T$. In the stationary row the new 0 agrees with the singleton.
The defect is repaired. This proves $d=0$.

## 2. Three and four owners

Use the notation and inequalities of the
[three-row count](TRIANGLE_GROUPS.md#3-a-count-for-one-or-two-unmarked-roots).
We recall the quantities to avoid any dependence on the size of
the full system. There are $n$ owners and $p$ parents. There are
$h$ heavy vertices and $j$ owners paying twice. Write $u$ for
nonpaying owners, $l$ for internal edges issuing no virtual mark
and $w$ for the sum of the positive parts of marks minus doubles.
Then

$$
p\le u+l,\qquad n+u+l+w\le4+j+h,\qquad
4j+2h+2+l\le n+5.
$$

Let $T_*$ be the number of real marks at the two marked terminals,
with multiplicity. Each terminal takes at most two doubles by the
three-double test. By §1 a terminal with only one real mark wastes
at least one mark. So

$$
w\ge |T_*-4|,\qquad 2h+T_*\le6.
$$

An owner paying twice needs two nonterminal receipts with two marks
each. Each of those receipts uses either two real marks or two
virtual marks from one parent of the payer's incoming color. Since
$n\le4$, at least one receipt uses real marks. Moreover when $n=3$
or $p=1$ both must use real marks. In a chain no parent has two
children. In a star the only issuer is the root and its children
have different incoming color from it. Thus

$$
2j+2h+T_*\le6,\qquad
4j+2h+T_*\le6\quad\text{if }n=3\text{ or }p=1.
$$

We need one more observation for a star. All virtual marks are at
one vertex. If that vertex has no real mark it takes at most one
double. Indeed all its doubles come from leaves. The root's single
edge and sixth edge meet it. Fix the incoming color of the root,
which no child edge forbids. With at least two doubles some double
is active, since the original single already uses this color.
Unused guards have at most two places. A guard blocking Clear
would have at least three active contacts, hence would belong to
a doubled parent with that incoming color by Direct. No leaf has
that color.

Here is the short case split. There are $3n+1$ doubles outside
the tree.

* If $T_*=2$, then $w\ge2$. The inequalities force $n=3$,
  $p=1$, $h=2$ for $n\ge3$. Both leaves spend all their doubles
  on the two heavy vertices. No real marks remain elsewhere
  except at the two terminals, which take none. The root still
  has two doubles and cannot send them anywhere.
* If $T_*=3$, the inequalities force $n=3,p=1,h=1$.
  The terminals take at most two doubles in total. The heavy
  vertex takes four. One remaining real mark at a nonterminal
  permits at most two doubles without virtual help. With virtual
  help it permits at most three, and then there are no virtual
  marks elsewhere. Even allowing the extra unmarked destination
  in the former case gives at most nine doubles.
* If $T_*=4$ and $p=1$, there are only two nonterminal real
  marks. If both are together they take at most four doubles.
  If separate they take at most two each, with at most one
  extra double where the virtual marks land. Thus at most five
  nonterminal doubles and four terminal doubles are possible.
* If $T_*=4$ and $p\ge2$, the inequalities force $n=3,p=2,h=1$.
  Here $w=0$, so each terminal has exactly two marks and takes
  two doubles. The tree is a chain. The leaf supplies the heavy vertex and
  uses both nonterminal real marks there. All three outside
  doubles of the root must reach the terminals. One terminal
  therefore takes two root doubles. Its defect color must be
  banned. Otherwise a double active fixing that color gives a
  joint root turn, and the defect occurrence prevents both
  doubles being inactive. At least one other color is free.
  The singleton test fixing that color forces all three remaining
  selector contacts across the three ports of the root guard.
  Both stationary pairs at this terminal read the free color.
  The three contacts include the sixth edge, since the original
  single would be inactive if the free color is 0, and if the
  free color is nonzero the two doubles on distinct ports would
  have to be the terminal color, already used in the defect.
  So the sixth edge meets this terminal and the original single
  does not. The root issues no virtual mark. Now no double of
  the middle owner can reach a vertex without a real mark,
  since only the root could obstruct its return. All six outside
  doubles from the two parents would have to fit at the two
  terminals.
* For $T_*>4$ there is no heavy or repeated payment and
  $w\ge1$, impossible for $n\ge3$.

This proves $n\le2$.

## 3. Two owners and seven doubles

Normalize the root $R$ to 0 and the child $P$ to 1. Call the
marked terminals $A,B$ in order of their defect colors 1,2.
Record at each vertex the numbers of doubles of types
$(R,1),(R,2),(P,0),(P,2)$. These loads must sum to
$(1,2,2,2)$. Write $a,b$ for the sixth-edge colors of the root
and child respectively, choosing any color for an absent edge.
All virtual interference is at the far end of the original single
of $R$, costs a second contact there of color $a\ne1$, and can
only forbid fixing 1 on the return through $P$.

Here are necessary tests used by the count. They allow unused
places and do not require every hypothetical sixth edge to exist.

**General test.** Count the defect, marked pair entries and doubles
against the two places per color. Four doubles must all come from
$P$, by the heavy rule. Where the fixed color $z$ is permissible,
suppose there is an active double and every unused label has
at most two active places. Then failure of Clear and Direct requires two doubles
from the owner of incoming color $z$ and, except for four doubles,
a sixth edge of that guard of color different from $z$. Indeed a
blocking guard needs three active contacts. The original single
is inactive, so the two doubled ports and the sixth edge are
needed unless four doubles are active.

**No real marks.** There can be just one such destination taking
doubles, and at most one double there, by the star observation.
This double comes from $P$. It must read 2, since otherwise
fixing 2 leaves an active double and at most three active contacts
(the root's original single consumes one 0 place). The two single
contacts of the root use just one port and no label can cover three.
Moreover $a=0$. If $a=2$, fixing 0 leaves the root's 2 and the
child's 2, so no other label can cover three ports with colors
1 and 2. This would give Clear.

**Terminals.** Allow no doubles at a singly marked terminal and
at most two otherwise. If a color other than the defect color is
unbanned, the singleton test needs three active contacts. With
multiple marks there must be exactly two, both with that pair
color. Any double forces both doubles on the same guard, since
the three active contacts cover all ports.

Also apply the general test fixing the terminal color when unbanned.
Only at $A$ might virtual interference prevent this. It would require
the two root single contacts, a child double, two stationary marks
and the defect, exhausting $A$. Both single contacts use one port
so no turn changing 1 can be free. Hence 0 and 2 are both banned.
If neither pair reads 1, the two pair colors are 0 and 2 and the
two single contacts and child double would all require 0 or 2,
one too many. If one pair reads 1, we have the two-mark case of
[the local two-step test](TRIANGLE_GROUPS.md#an-edge-entering-a-terminal).
It forces three selector contacts on distinct ports of one label,
again impossible. The test needs just the two pairs and their
bans, independently of where their partners are.

**One real mark at a nonterminal.** Unless the root's two single
contacts intervene, use the one-mark rule. Every double has the
omitted color. Indeed if a double is active fixing the omitted
color, the at most three active contacts must cover one guard,
forcing two doubles and contradicting the one-mark pair rule.
For two doubles the owner reads the pair color and its sixth
edge reads the ban.

We can also use this rule if a root double reaches the vertex.
Suppose both single contacts of the root meet it and $a\ne1$.
With just one root double, fix either unbanned color making
that double active. The root guard uses at most two ports and
three contacts, and all other labels together have at most two
contacts. Clear works since the root has minimum depth.

With two or more root doubles, choose a nonzero unbanned color.
Any active root double gives the immediate joint turn since all
other labels together have at most one contact. Thus all root
doubles must read the chosen color, necessarily two 2s.
Then $a=0$ by the color bound, so both 0 places are used too.
No child double fits, and the one-mark proof needs no return
through a child.

**Other nonterminals.** Apply the general test at every unbanned
color. The two real marks and two doubles leave at most two
places for an unused label. With just one double and two real
marks, an unused label might have three active places only if both
stationary pairs read the fixed color. Allow that exception. When allowing interference at a nonterminal,
reserve places of colors 0 and $a\ne1$ and skip the test fixing 1.

### The count and the last turn

The Lean check starts with one group for each terminal, containing
its assigned row. It inserts the two remaining assigned ends and
both ends of the third row, each into any existing group without
the same row, or into a new group. This gives 67 lists before
removing symmetries. The assigned pairs each have two choices,
the third row has six choices of pair and ban, and $a,b$ each
have three choices.

For each list, form the allowed loads above and ask if one from
each group sums to $(1,2,2,2)$, including the option of one
unmarked destination when $a=0$. In base 16, lowest coordinate
first, the target is 8737. With at most seven groups and at
most two of each type at any one group there are no carries.

The surviving shape and two forced loads are

| Vertex | Stationary marks by row | Doubles |
|---|---|---|
| $A$ | first and third | $(0,0,1,1)$ |
| $B$ | second | none |
| $D$ | first and third | $(1,0,1,1)$ |
| $E$ | second | $(0,2,0,0)$ |

In particular the agreeing ends of both the first and third
rows are $A,D$. At $D$ the two stationary entries and the
three doubles leave just one spare place. There is no virtual
interference. The general test forces every unbanned color to
be 1, since only the child sends two doubles. Thus 1 is unbanned
at both $D$ and $A$. At $A$ there is no room for two single
contacts either. At both vertices, fixing 1 requires the child's
sixth edge, so it joins them.

**Turn $A,D$ together fixing 0.** The two stationary pairs and
the child's sixth edge are internal. Both vertices are exhausted.
On the child guard put 0 on the single port, and on the root
guard avoid 0 on the port of the one 1 edge to $D$. This covers
every active crossing edge. The defect becomes $0,2,2$.
Hence the tree has no child.

## 4. One owner, many selectors

We are left with the root $R$, its guard $G$, and the agreeing
ends of the three mixed rows. **All four doubles reach these
ends.** Indeed a double from a root to an unmarked vertex gives
an extension or a return by the
[no-real-mark argument](TRIANGLE_TWO_ROWS.md#2-paying-for-the-excess-over-the-marks).
This is where maximality matters.

There might still be arbitrarily many other selectors. We can
do the last turns with **one auxiliary selector** in their place.

### Identifying selectors

Choose some stationary triangles to move, besides $R$. Keep every
other stationary triangle fixed. Give the three ports of each
selector other than $G$ numbers $0,1,2$ in any order. Require all
these selectors to use the same permutation in these coordinates.
We can arrange this initially since every stationary pair agrees.
A turn of the auxiliary selector means turning all its copies.

For every remaining place of original color $c$ at a moving
triangle, impose the following test, even if the place is unused.
Supply an auxiliary port $i$ and require at each stage that

$$
(\text{current color},c,\text{color on auxiliary port }i)
$$

is good. For an actual selector edge use the number of its port.
At a place without such an edge choose any number. Impose one
further condition. For each $c$, the new colors at all these
places of original color $c$, together with $c$ itself, use at
most two colors.

These tests cover unknown rows in three ways.

* With one moving end of a selector edge, the first test is exact.
* With two moving ends, write their new colors $a,b$ and the
  selector color $s$. We checked $(a,c,s)$ and $(b,c,s)$.
  If $a\ne b$ then one of them is $c$ by the second test, so
  $(a,b,s)$ is good too.
* A monochromatic stationary row remains good by the second test.

Check the three mixed stationary rows separately, allowing their
singleton to be any possible remaining place or to stay fixed.
Rows with no moving stationary end stay good. For the guard $G$
keep the actual rows, including its possible sixth edge. Thus
any successful sequence for this stronger problem lifts to the
original system. Nothing requires the other selectors to have
disjoint sets of neighbors.

### What is counted

The [enumerator](../research/blockers/one_owner.py) calls the
terminals $A,B$ in the order 1,2. Assign one mixed row to each
as in §3. Choose the other agreeing ends and the two ends of
the extra row, excluding loops. Sort the anonymous vertices by
the lists of rows marking them. For each choice of pair and
ban colors, record at each of these vertices and terminals

* the numbers of incoming 1 and 2 doubles of $R$,
* whether the original single edge arrives,
* whether the sixth edge of color $q$ arrives.

The original single may meet one recorded vertex and the sixth
at most two. Any missing end stays fixed. An absent sixth edge
can be included with both ends fixed. The local tests in
`options` are as follows.

1. Reserve places for the defect, the marked pair occurrences
   and the specified guard incidences. Fill every color to two
   places, calling the remaining places spare. The outside loads
   must total two 1s and two 2s.
2. A terminal with one mark has the four contacts of §1 on a
   guard other than $G$, hence no contact with $G$. With
   multiple marks it has at most two doubles. If a turn changing
   the defect is unbanned, all three remaining contacts must
   cover one guard. There must be two marks, both pairs reading
   the fixed color. If any guard contact belongs to $G$, two
   must be doubles and one must be on its single port.
3. At a singly marked nonterminal a double reads the omitted
   color by the one-mark rule in §3. With two doubles the pair
   reads 0 and the sixth edge reads the ban there. With one
   double, fixing the pair color requires three active contacts
   across another label, since $G$ itself can meet only two
   ports there. Thus any other $G$ contact must read the pair
   color.
4. Try each unbanned fixed color $z$, requiring the terminal's
   own color at a terminal. If a double is active and fewer than
   three spare contacts are active, no other label can block.
   For $z\ne0$ we have the joint root turn. For $z=0$, failure
   of Clear requires four doubles or at least two doubles and
   an active sixth edge.

These conditions give 2,264 profiles. For each one try the
[group turn](TRIANGLE_GROUPS.md#1-which-vertices-can-turn-together)
on each union of fixed-color components among the marked vertices,
including or excluding $R$ to separate the appropriate terminals.
Only the agreeing ends of a stationary row banning the fixed color
must stay together. For the other selectors count every active
spare place in the group against the cut. At a singly marked
terminal fixing its ban we count just one, since both active
edges are on the common port. A total at most two leaves a clear
port on every other label. On $G$ require a clear single port or
at most one crossing active double. This suffices independently
of the pairing of doubles. It handles 2,086 profiles.

### Replaying the remaining turns

For the 178 remaining profiles keep $A,B$ and every marked
nonterminal with at most two spare places available to move.
Freeze the rest. Order the doubled ports by their 1 edges and
try both placements of the 2 edges, identifying identical
placements. This gives 207 boards. On each, include the three
mixed rows for every possible location of the singleton, as
described above. A singly marked terminal has no spare place
for a singleton since all four of its other places are known
selector contacts.

Try **all numberings** of the auxiliary contacts. At a singly
marked terminal the four port numbers, ordered with the common
port first, are $i,i,j,k$ with $i,j,k$ distinct. Elsewhere
allow each number independently, even when some choices would
violate a port bound. Renaming the auxiliary ports simultaneously
does not affect solvability.

The search found 282 plans covering the 207 boards. After the
initial selector choices each plan consists of at most two
simultaneous turns. Each turns a specified set of triangles by
one transposition. At every stage the tests above hold, and
the final defect has two entries equal. As usual a simultaneous
turn preserving all rows is a union of component exchanges,
since a row with exactly one fixed entry requires its other
two entries to move together.

This proves repair in the one-owner case, completing the argument
at every finite order.

## 5. Verification boundary

[TripleOwners.lean](../proofs/bk9-core/TripleOwners.lean) checks
the second turn of §1, the arithmetic of §2 from the incidence
bounds, the seven-double count by kernel reduction, and the
last turn in §3.

[TripleReplayOwner.lean](../proofs/bk9-core/TripleReplayOwner.lean)
checks the shared-edge and monochromatic arguments and copying a
turn to other selectors. Its replay checker reads the
[generated boards and plans](../proofs/bk9-core/TripleOwnerCases.lean).
Cell $3i+c$ is the occurrence of original color $c$ at vertex $i$,
or port $c$ on a selector. The root index is followed by the guard,
the auxiliary selector and a frozen vertex, in that order. The
first two entries of a plan name initial permutations, and each
move gives the fixed color and a bit mask of the vertices turned.
An empty second move pads a one-move plan.

The Lean checker computes all intermediate colors, checks the
explicit rows and the defect, and forms a mask of forbidden
auxiliary ports for each spare occurrence at either step. It
tries all six simultaneous renamings. It normalizes the first
leaf's three ports, or just the first port if there is no leaf.
This checks 13,863 vectors by kernel reduction. Python instead
uses restricted growth strings, removing all global renamings,
so reports 11,811. The two normalizations cover the same choices.

This is a computer-assisted proof. The forest reduction and
derivation of the local restrictions are mathematical arguments.
Python generates the one-owner profiles, tests the first cuts
and extracts the boards. Lean checks the supplied boards and
plans, not the completeness of that Python reduction. The
translation to exchanges on the original triangles also remains
a paper argument. This is not an end-to-end Lean theorem about
the original system.

From the research branch, reproduce the count, compare the
generated certificate and check all nine Lean modules with

    python3 research/blockers/one_owner.py
    python3 research/blockers/one_owner.py --lean | cmp - proofs/bk9-core/TripleOwnerCases.lean
    cd proofs/bk9-core
    lake env bash -c '
      set -eu
      work=$(mktemp -d)
      export LEAN_PATH="$work:$LEAN_PATH"
      for f in TripleCascade TripleReturn TripleBoundary TripleTwoRows TripleGroups TripleCluster TripleOwners TripleReplayOwner TripleOwnerCases; do
        lean -DwarningAsError=true -o "$work/$f.olean" "$f.lean"
      done'
