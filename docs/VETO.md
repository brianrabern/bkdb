# What holds a veto in place?

[The branching argument](VETO_BRANCH.md) now gives repair through
39 four-cliques and describes how a veto can change color.

In the [single-rainbow problem](RAINBOW.md), a repair exists if
**there are at most 28 four-cliques**, or if **the row–clique incidence
graph has no cycle of length at most 36**, with no restriction on order.
We start with a prescribed witness having exactly one rainbow. We keep
at most one rainbow at a time and at most two exceptional rows per
[switch](WIDTH.md#the-exact-test).

Even with short cycles, a trapped minimum has **at least six individually
recolorable rows** at the ends of chains starting on wall panels. We
can lift the last veto on a shortest such chain. The difficulty is that
an earlier veto can lose a supporting row and still stand.

## Count the sixth row too

We work in the fully occupied case. Each low row meets four distinct
four-cliques. Each clique has eight distinct rows, two at each port.
A low assignment is live if the four colors can be permuted at each
clique avoiding all assigned entries at their ports. The blank has
no entry. A wall has six equal entries on three ports, its panel.

Suppose we are trapped. Minimize the number $w$ of walls among
reachable live assignments with the original blank. The
[first-visit argument](RAINBOW.md#1-first-visits) gives $w\ge2$.
Call the blank and all wall panel rows *roots*.

At each wall we previously obtained five forced rows and fifteen
fixed vetoes. We can count all six rows by allowing a second kind
of veto. Say a clique **objects** at a row if some choice of color
there makes the clique impossible to color or makes it a new wall.
Otherwise the row is *free there*. We allow a new permutation at
that clique for each choice.

* A clique objects to at most one alternative at an occupied row.
  Indeed, one legal permutation excludes at most one color. If the
  row can complete a new wall, it is the exception on a panel with
  five matches. Then every choice is legal and only the matching
  color can complete a wall. See [the panel argument](RAINBOW.md#2-follow-a-wall).
* Thus a row with at most two objections can change to a different
  color. Minimality keeps the wall set unchanged. Call such a row
  *loose*. Call a row with at least three objections *tight*.
* All three outside cliques must object at each wall row. Otherwise
  changing that row destroys the wall. The panels are disjoint, and
  all four cliques must object at the blank.

So there are at least $1+6w$ roots and at least $4+18w$ objections
at roots. We no longer need to maximize the number of rigid walls.

## Links

Write $x\xrightarrow{q}y$ if $q$ is outside the walls, objects at
$x$, and has a colored row $y$ free there such that **every change**
at $y$ leaves $x$ free there. This is a local test. It says nothing
yet about whether the other cliques let $y$ change.

There are two ways to find links.

1. If $x$ is the exception on a near wall, use any of the five
   matching rows. After one changes, varying $x$ makes at most
   two exceptions. A legal permutation still exists. A new wall
   through $x$ would have the old matching color by panel overlap.
   Its omitted port would have to be the original omitted port,
   since that port still takes the matching color when we restore
   $x$ to it. The changed entry rules this out.
2. Otherwise an objection requires a port fixed to some color $a$.
   On a movable port where $a$ occurs just once, use its sole
   occurrence $y$. This row is free there. A near wall with $y$
   exceptional would force the omitted port to be the only fixed
   one and its color to be $a$, contradicting the exception.
   After changing $y$, one of the old permutations survives by
   mobility. The [transfer lemma](RAINBOW.md#where-can-the-blank-go)
   also puts $a$ on the port of $y$. Thus the port of $x$ moves.

Here is a detail in the second argument. Could $x$ now be the exception
on a near wall of color $b$? In the surviving permutation the omitted
port takes $b$, so $b$ differs from the fixed color at $x$. Put $b$
at $x$ **before** changing $y$. The old permutation works. The panel
now has at most one exception, at $y$, so any change at $x$ was
already legal. Nor could $x$ originally complete a wall, since an
exception has a movable port. This contradicts the original objection.

If $x$ is a root, $y$ must be tight. Otherwise recolor $y$. It is
outside the roots, since it is free at a nonwall clique. The same
root $x$ now lacks a required objection. Thus $y$ has three
objections and $q$ is its **only** free incidence. Two different
cliques cannot count the same such row.

## The local inequalities

Choose any set of rows $P$. At a clique let $t$ count all rows
where it objects, $a$ count those in $P$, and $h$ count distinct
ends of links from $P$ there. Put $z=1$ at a wall and zero elsewhere.
Then

$$a\le 2h+2z,\qquad t+2a\le4+3h+2z.$$

At a wall $t\le2$. Elsewhere $t\le4$, since at most two ports
are fixed, and on a near wall only the omitted port and the exception
can contribute. A counted exception gives five ends. Otherwise count
fixed ports serving $P$. With one fixed port we have $t\le3$,
$a\le2$, and at least one end if $a>0$. With two fixed ports each
one serving $P$ gives at least two ends. The colors are different,
so these sets of ends are disjoint. These are the two lower bounds
in `exitCount`, from the same sink component used in the first visit.

Take $P$ to be the roots and sum, writing $T,A,H$ for the totals
and $m$ for the number of cliques. Every end costs three objections
elsewhere. Hence

$$A+3H\le T,\qquad T+2A\le4m+3H+2w.$$

Cancel $H$ to get $12+52w\le4m$. In particular $m\ge29$.

## Why a trap needs a short cycle

Follow links from the roots. For now require each new row to miss
every **earlier** clique on the chain, apart from the link just used.
Every endpoint is tight. Indeed, if the last row could change by the
two-objection rule, the entire prefix would survive at another minimum.
The preceding row would now be free at the last clique. This is
impossible for a root, and otherwise gives two free incidences,
contrary to induction applied to the prefix in the new minimum.

Let $S_n$ contain all rows reached in at most $n$ steps and let
$s_n=|S_n|$. Suppose there is no cycle of length at most 36. A
proposed next row meeting an earlier clique closes a nonbacktracking
segment. If the earlier link was step $j$ and the new link is step
$k+1$, this gives a closed walk of length $2(k+2-j)$. Taking a
shortest segment between repeated vertices gives a cycle. Thus
$j\le k-17\le n-17$.

There are at most $s_{n-17}$ possible earlier cliques, since the
row reached at each has just one free incidence. Each clique has
at most seven other rows, each counted at most four times. Already
reached rows still have a unique free incidence. Apply the first
local inequality to $P=S_n$. Ordinary ends lie in $S_{n+1}$ outside
the roots and count at most once. Thus

$$3s_n+2+10w\le 2s_{n+1}+56s_{n-17},$$

taking negative subscripts as zero. Inductively $5s_{n+1}\ge7s_n+1$.
Indeed $(7/5)^{17}\ge280$, so previous growth gives
$56s_{n-17}\le s_n/5$. This is impossible in a finite graph.

Lean states the obstruction as `ShortReturn B 17`. It records the
walk and its closing incidence directly. The short-cycle formulation
above uses the elementary repeated-vertex observation.

## What happens when a chain crosses itself?

Drop the restriction on earlier cliques. Start at wall panel rows
only. Let $S$ be all tight rows reachable by links and $L$ all
loose rows reachable by links. The $6w$ starting rows give at least
$18w$ objections. Subtract at most $2w$ wall contacts and divide
by two to find at least $8w$ other tight rows. Hence $|S|\ge14w$.
Apply the first inequality again to $S$. Tight ends count once and
lie outside the starting panels. Loose ends count at most four times.
Thus

$$3|S|\le2w+2(|S|-6w)+8|L|,\qquad |L|\ge3w.$$

Allowing the blank as an additional start gives $|L|\ge3w+1$ by
the same count. The recolorings are individual. Their simultaneous
legality is not asserted.

**The first lost link.** Among reachable minima with the same blank
and wall set, take a shortest chain from a wall panel to a loose row
$y$. Write its last link as $x\xrightarrow{q}y$. Recolor $y$,
preserving the walls. Now $x$ is free at $q$. If the prefix survived,
$x$ would be a root missing an objection or a shorter loose endpoint.
The latter contradicts the choice across minima.

At the first lost link $u\xrightarrow{r}v$ the prefix to $u$
survives. The same argument shows that $r$ **still objects** at $u$.
The changed row $y$ must meet $r$. It cannot itself serve as a link
end from $u$ either before or after the change. Indeed, its own
objections are unchanged since the other entries and wall set
are unchanged, so this would give a shorter chain to a loose row.
By the local inequality at $r$ applied to $\{u\}$, some
$u\xrightarrow{r}w'$ works afterwards. Here $w'$ is tight and
different from both $v$ and $y$. It could already have worked before.

The remaining problem is to keep a route back to the panel when
a veto loses one support but retains another. The cycle bound and
the lost-link conclusion are separate necessary conditions. We
have not shown that the same chain witnesses both.

## Lean files

All statements use the namespace `Reopen.Door`.

* [Veto.lean](../proofs/bk9-core/Veto.lean) proves `release`,
  `releaseNear`, `prepare`, `charge` and `uniqueHelper`.
* [VetoCount.lean](../proofs/bk9-core/VetoCount.lean) proves
  `expansion`, `price` and `through28`.
* [VetoTrail.lean](../proofs/bk9-core/VetoTrail.lean) proves
  `rigidTrail`, `tally`, `shortReturn` and `repairOrReturn`.
* [VetoChange.lean](../proofs/bk9-core/VetoChange.lean) proves
  `looseRows`, `looseMove`, `sameObjections` and `interference`.

Conjecture 12.1 and the general single-rainbow problem remain open.
