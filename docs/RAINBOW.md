# Eliminating one rainbow

[One extra blank](ONE_EXTRA_BLANK.md) now gives repair through
two blanks at every order. Here we impose the stricter bound of one.

Start with one rainbow. Allow at most one at a time, and at most two
rows seeing all four colors between consecutive witnesses. Use the
[width-one moves](WIDTH.md#the-exact-test). We consider the fully
occupied case. Each low row reads one port in each of four distinct
four-cliques. Each port is read twice, and a clique has eight distinct
rows.

[Counting the supports of vetoes](VETO.md) improves the bound below
to 28 cliques and gives a repair at every order in incidence girth
greater than 36. [Branching and copying](VETO_BRANCH.md) raise the
unconditional repair bound to 39 cliques.

**Results.** Choose a missing color for each nonrainbow row. Leave
the rainbow blank. Call a clique a *wall* if three of its ports
have all six entries the same color.

* **At every order, one wall or none suffices for a repair.**
  We test this only at the start, and any one choice of the missing
  colors passing the test suffices.
* **Through nine cliques every single rainbow can be repaired.**
  No assumption of colorability or of a favorable starting choice
  is needed.
* **At every order a trap forces two disjoint sets of six rows.**
  We can reach a witness with the original rainbow where, for each
  of two cliques, six rows on three ports all miss a common color
  $a$. At least five of these rows see **all three other colors
  outside that clique**. The two colors $a$ need not agree.

The last conclusion is necessary. Its presence does not certify a
trap. The general case of one rainbow is open.

## 1. First visits

Use the equivalent low-row game. A state is live if each clique has
a permutation avoiding the colors on its rows. A move can recolor
one row, fill the blank, or fill it and erase another row in one step.
The width theorem translates a winning play back to the required
switches. For now use just slides, with no preparatory recoloring.

Suppose we are trapped. At every reachable blank the four incident
ports are fixed, with four distinct colors. Indeed, a repeated color
would leave a color free at the blank. Since the cliques can choose
their permutations independently, even one movable port would permit
a repetition. Here *movable* means that two legal permutations give
the port different colors.

Let $S$ be the rows we can reach with the blank by slides. For every
clique $q$ meeting $S$, choose a shortest walk taking the blank to
any of its rows, say $x$ on port $i$. Write $d(q)$ for its length.
No row at $q$ has changed before this first visit, apart from erasing
$x$. In particular every original legal permutation still works.
Port $i$ was fixed originally, say to $a$.

### Where can the blank go?

**Transfer lemma.** If $j$ was movable we can put $a$ on $j$ while
respecting the original rows on all other ports.

*Proof.* Give $j$ the singleton list $\{a\}$ and keep the old
available lists elsewhere. If Hall fails, a deficient set contains
$j$. Removing $j$ leaves a set $U$ whose original lists have union
of size exactly $|U|$ containing $a$, by the old matching. It
contains $i$, since the old matching uses $a$ there. Each list has
size at least two. If $|U|=2$, those two ports could exchange their
colors, contrary to $i$ being fixed. If $|U|=3$, the one remaining
port $j$ was fixed. □

Thus if exactly one row $y$ at $j$ has color $a$, slide to $y$.
Put $a$ at $x$ and use the transfer. This works even if $x,y$ share
other cliques, since all other incident cliques veto different colors
at $x$. Count $y$ as an exit of $q$. Write $E_q$ for all these exits.

**No exit belongs to two cliques' exit sets.** Suppose $q,r$ both
claim $y$, with $d(q)\le d(r)$. Reach $q$ as above and slide to $y$.
Until the last step, every original permutation at $r$ still works.
If the blank at $x$ also touched $r$, putting $a$ there preserves
all these permutations, since $r$ vetoes a different color. Erasing
$y$ imposes no restriction. So its port at $r$ is movable with $y$
blank, a contradiction. Also every exit was initially colored.

### The count

Two ports each reading $a,a$ have a special property. **None of their
four rows belongs to $S$.** At the first such visit both ports still
see $a$ and only $a$. Interchanging their port colors gives the blank
a movable port.

We claim that the number of contacts of $q$ in $S$ is at most

$$4|E_q|+2\,\mathbf{1}_{q\text{ is a wall}}.$$

Index colors by their ports in an original legal permutation. Draw
an arc from a port to every port whose color it can use. A sink
strong component has at least two ports, since each port can use
at least two colors. Every port in it is movable by rotating a cycle.
It misses $i$. If it has size two, each of its ports sees both outside
colors on its rows. Thus each gives an exit. If it has size three,
each sees $a$. A single occurrence gives an exit. With at most one
double we again have at least two exits. Two doubles leave at most
four reachable contacts. Three doubles give a wall with at most two
reachable contacts. This proves the claim.

Let $w$ count walls meeting $S$. Each row in $S$ has four contacts.
The exit sets are disjoint and miss the original blank, so

$$4|S|\le 4\sum_q |E_q|+2w\le 4(|S|-1)+2w.$$

Hence $w\ge2$. This proves the first result.

## 2. Follow a wall

Now allow preparatory recolorings. Among reachable states with the
original blank minimize the number of walls. In this section we change
only one occupied row at a time, maintaining liveness and this minimum.
A *panel* is the six rows on three specified ports. A *near wall*
has five entries $a$ on a panel and one exception. We call the five
the matching rows.

At a wall or near wall, the fourth port has to take $a$. The other
three colors can be permuted to accommodate **any individual change**
on the panel. After the change, at most two entries there differ
from $a$, so at most two of the nine assignments of colors to ports
are forbidden in addition to excluding $a$. Each forbids only two
of the six permutations. A near wall cannot also be a wall, since
the port forced to $a$ cannot see $a$ and two panels share at least
four rows.

### Three alternatives and three other cliques

Fix a row $y$ of color $a$ on a wall panel at $q$. Consider changing
it to any of the other three colors. The wall at $q$ disappears.
Each other incident clique can rule out at most one alternative,
counting both failure of liveness and creation of a new wall.

Indeed, if a change could create a new wall, this clique already
has a near wall with $y$ as the exception. Every change is legal
there and just the matching color can complete a wall. Two possible
panels share rows other than $y$, so they cannot prescribe different
colors. If no new wall can arise, an old legal permutation rules
out at most one choice.

By minimality, the three other cliques must therefore account for
three distinct alternatives. It follows that

1. Different walls have disjoint panels. A second wall at $y$ would
   rule out nothing.
2. No row of a wall panel is a matching row of a near wall. Changing
   a matching row there is legal and cannot create a new wall.
3. If $y$ can change individually, the change replaces $q$ by
   exactly one new wall and preserves the minimum. This happens
   precisely when $y$ is the exception in some near wall elsewhere.
   For the converse, use the color accounted for by that near wall.
   Neither of the other two cliques can object.

### Five forced rows, simultaneously

Call a panel row forced if it cannot change individually with the
other lows held fixed. Clique permutations may change freely. Call
a wall rigid if at least five of its panel rows are forced.

Moving a wall by changing $y$ preserves every forced panel row of
every other wall. Indeed, a previously forced row $v$ there could
become movable only by becoming the exception of a near wall. If
that panel misses $y$ it was already a near wall. If it contains
$y$, then $y$ is a matching row there, impossible since $y$ belongs
to the replacement wall.

Choose a minimum with as many rigid walls as possible. Suppose a
nonrigid wall remains. Mark any one row of its panel. Change a
movable row other than the mark. The replacement wall is again
nonrigid, by maximality and the preceding paragraph. Mark the
changed row there and repeat.

Why must this stop? Each departed panel leaves five matching rows
in a near wall. None can be used at the next step. Its exception
is the current mark, so it too is safe from the next step. After
that step the old exception is itself a matching row of the more
recently departed panel. Inductively all the old near walls persist.
In particular each step saves the previous mark for good. The marks
saved are distinct, a contradiction in a finite graph. This proves
simultaneous rigidity.

## 3. Counting fixed contacts

For a forced row in a wall panel of color $a$, each of the other
three colors must be vetoed at some other clique. Otherwise that
row could change. Thus the three outside ports are fixed to three
distinct colors. This proves the stated obstruction in terms of the
high colors alone, since at least two walls remain.

Write $m$ for the number of cliques and $w$ now for **all** walls
at the simultaneous minimum. Every clique has at least two movable
ports by the sink argument. A wall has three. So at most $4m-2w$
contacts are at fixed ports. The blank needs four and the disjoint
panels need at least fifteen each. Therefore

$$4+15w\le 4m-2w,\qquad 4+17w\le4m.$$

Since $w\ge2$, we must have $m\ge10$. Equivalently, through nine
cliques (18 lows) the rainbow can always be removed. This bound
concerns reconfiguration from a prescribed witness. The earlier
[existence bounds](HIGH_CLIQUES.md) concern finding any coloring.

## Verification and scope

All the mathematical results above are formalized for fully occupied
finite networks. The Lean namespace is `Reopen.Door`.

* [RainbowDoor.lean](../proofs/bk9-core/RainbowDoor.lean) proves
  `transfer` and the local estimate `toll`.
* [RainbowSearch.lean](../proofs/bk9-core/RainbowSearch.lean) proves
  `inaccessible`, `exitRow`, `twoWalls` and `repair`.
* [RainbowWall.lean](../proofs/bk9-core/RainbowWall.lean) proves
  `bans`, `persist`, `simultaneous`, `forced` and the high-color
  alternative `alternative`.
* [RainbowCount.lean](../proofs/bk9-core/RainbowCount.lean) proves
  `count` and `small`, the unconditional nine-clique result.

[The first-visit search](../research/blockers/rainbow.py) is a
separate implementation. It tries the slides of Section 1, changing
one clique per switch. It replays each success from the original
witness and checks both limits directly. A stall is inconclusive.
The 100 seeded examples have four initial vetoes, 16 cliques and no
walls. All were repaired in one or two switches. The search stalls
from both sides of the first two [layered examples with distinct
low neighborhoods](REOPEN.md#distinct-low-neighborhoods), which
have many walls. On those same examples the script checks a separate
leaves-first schedule using two and six switches respectively, from
either side. The [one-blank theorem for the paired layers](WIDTH.md#why-the-old-layers-need-only-one-blank)
uses preparatory recolorings.

[Following the vetoes](VETO.md#what-happens-when-a-chain-crosses-itself)
leads to rows that can change. It remains to carry a change back to
a panel when an earlier veto loses one of its supports.
