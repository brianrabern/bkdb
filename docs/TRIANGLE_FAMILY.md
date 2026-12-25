# Five charges per selector

There is a strict version of the [twelve-edge-end inequality](TRIANGLE_MIXED.md#4-twelve-edge-ends).
It holds separately for every member of a family. The argument
uses no bound on the number of vertices or labels.

**One board.** Use the [degree-four board](TRIANGLE_GROWTH.md#1-one-board)
with at least three distinct demands and a distinct guard at each.
For now every guard port is a path from its demand. Allow arbitrary
background labels, including two disjoint edges on any port.
Discard labels with an empty port. Write $a$ for the number of demands
and $r_i$ for the number of edges of background label $i$, counting
occurrences before choosing ports. If every choice connects the demands,
then

$$3a\le\sum_i(r_i-1).$$

In particular, **$k$ background labels cannot suffice if $5k<3a$**.
This statement is color-free. It counts every background label, including
a projection from another board. Section 5 separates out those projections
in the three-board setting. Section 6 treats split guards.

[Two singleton ports revisited](TRIANGLE_FOUR.md) improves the
count on boards where each background label has just one color.

## 1. When another demand intervenes

Put one demand and one path $dmt$ of its guard $P$ inside. A label
blocks if all three of its ports cross. There are at most five incidences
available to the other labels inside, so exactly one blocks in a trap.
Call the path a direct client if a background label blocks. If another
demand guard blocks, call the path exceptional.

Here is the difficulty with several mixed labels. In a trial with a
disjoint port, one end of an edge may meet three edges of a *different*
background label, one per port. Call these three incidences a star.
We will assign a different star to every exceptional path.

We need the following version of the [five-incidence argument](TRIANGLE_MONO.md#2-five-incidences-suffice).
Start with a set $S$ containing a demand and leaving at least two demands
outside. Some labels are retired with a port wholly inside, including
the guards of the inside demands. Suppose at most five live incidences
remain inside and an outside demand guard $H$ blocks.

* Exactly one of the middle and tip of each path of $H$ is inside.
  Otherwise either the path misses the cut or we can include its
  demand, retire $H$ and leave at most two live incidences.
* Write $q_1,\ldots,q_n$ for the outside middles. There are $6-n$
  incidences of $H$ inside. Add its demand and try each $q_i$
  separately. Each trial needs a blocker using at least one of the
  remaining $n-1$ old incidences and at most two at $q_i$. Hence
  $n=2$ or $3$, and repeated middles are impossible.
* A single label cannot block all three trials when $n=3$.
  A port missing $S$ must hit all three middles. It belongs to
  a background label and has an edge joining two. Include just
  that pair if the other edge misses it, and otherwise all three.
  The chosen port avoids the cut. At most two new incidences are
  free, and if one old incidence is left the blocker had to take
  both new incidences at each middle.
* Thus some label $K$ spends one old incidence to block two trials,
  say the first two. If $n=3$, another label $L$ spends the other one
  on the third trial. **Every outside middle is full**, with two
  incidences of $H$ and two of its trial blocker. In particular $S$
  had exactly five live incidences.

The two ports of $K$ missing $S$ meet both $q_1,q_2$ once each.
Thus $K$ is a background label. An edge joining them gives an immediate
clear cut by including both. The following two observations will also
be useful.

**No retired contact outside.** If $n=2$, the third path has its
middle inside and tip $s$ outside. If $s$ has any retired incidence,
try adding $s$ with the demand of $H$. Only $K$ can block, since
at most two incidences are available at $s$. Both its missing ports
must now meet $q_1,q_2,s$. These vertices are distinct and each
port has only one incidence at each. Include the pair joined on one
port. All three vertices had both available incidences taken by $K$,
so this clears the cut. Thus **no outside end of a path of $H$ has
a retired incidence**. In particular $H$ cannot own an initial client
of a retired monochromatic label. Such a label must meet both ends
of the client's last edge, since it has at most two incidences at
either vertex.

**A disjoint port and a star.** If both missing ports are paths
$q_1u q_2$ and $q_1v q_2$, try adding the two middles with $u$, then
with $v$. Otherwise use a disjoint port $q_1u,q_2v$ and try adding
$q_1,u$ and $q_2,v$ separately. In each case add the demand of $H$
and use an indicated path. The only new room is at $u$ or $v$.

Unless one trial is blocked solely at its new vertex, we have $n=3$
and $L$ must block both trials. Its two ports missing $S$ must
each meet $u,v,q_3$. These vertices are distinct. The middle $q_3$
was full, and a repeated middle of the two paths of $K$ would have
no spare incidence. Thus $L$ is a background label. If one missing
port is a path on these three vertices, combine all three trials.
Otherwise one edge joins two of them and the second edge misses
that pair, so combine the corresponding two trials. These unions
respect the port of $K$, even in the disjoint case. Each of $u,v$
has at most one free incidence after the two contacts with $L$,
and $q_3$ has none. This clears the cut.

Consequently a trial is blocked at its new vertex alone. This
requires the disjoint case, say at $u$, with one incidence of $K$
and a star on the other three. The star belongs to a background
label. Indeed a demand guard there would have three paths with tip
$u$. Each of their initial cuts needs $K$ at $u$ and twice at its
middle. The three middles are therefore distinct and different from
$q_1,q_2$. The other missing port of $K$ misses $u$ and must meet
all five vertices. Two edges cannot do that.

## 2. Paying for exceptions

Return to $S=\{d,m,t\}$. For $i=1,2$ consider the initial cut of
the path of $H$ with middle $q_i$. At $q_i$ only $K$ is available,
with two incidences. At its tip in $\{m,t\}$ at most two incidences
are available to any other label. Thus $K$ must block this cut
and meet that tip. It has only one old incidence. The two tips
coincide, and they must be $t$ since $m$ would need five incidences.

Read the star at $u$ backwards. The unique nonstar edge $uq_1$
identifies $K$ and $q_1$. The other two incidences at $q_1$ specify
the path of $H$ and hence its tip $t$. At $t$ there are the two
tips of $H$, one incidence of $K$ and the tip of the original path.
This recovers the original path uniquely. We may therefore reserve
all three star incidences for this exception. No demand path meets
$u$, so no direct charge uses them.

One further consequence will matter below. **When a demand guard
blocks an initial path it uses two distinct tips at that path's tip.**
Two edges of a single port at a middle cannot serve instead.

## 3. Counting the ends of one label

Fix a background label $Y$ with $r$ edges. Write $f$ for its direct
clients, $b$ for exceptions assigned to its stars and $e$ for the
additional reservations in §5 (zero in the one-board theorem).

For each direct client charge the ends of $Y$ according to its degree
$j$ at the middle, as in the [original count](TRIANGLE_MIXED.md#4-twelve-edge-ends).

| $j$ | Middle | Tip |
|---|---:|---:|
| 0 | 0 | 3 |
| 1 | 1 | 1 |
| 2 | 2 | 0 |

The blocker must meet all three ports. A tip charged one needs two
incidences of $Y$, so at most two such tips share them. A middle
charged one leaves room for no charged tip at that vertex. A middle
charged two or a tip charged three exhausts the vertex. Counting
the reservations too gives

$$2f+3(e+b)\le 2r.$$

The first row of the table pays one extra. Suppose $f+e+b=r>0$.
Then $e=b=0$, every incidence is paid for, and the first row never
occurs. Every vertex meeting $Y$ has one of three forms.

| Degree in $Y$ | Direct middles | Tips charged one |
|---:|---:|---:|
| 1 | 1 | 0 |
| 2 | 1 | 0 |
| 2 | 0 | 2 |

The first line allows an additional tip charged zero. This is why
we must look at a path ending at another path's middle.

## 4. Equality cannot occur

**First suppose a path $P$ has middle $q$ with two incidences of $Y$.**
Its tip $m$ has at least one incidence of $Y$. By the table the only
room for a tip charged zero is on the first line. Thus $m$ is the
middle of another direct client $Q$, whose tip $t$ has the last form
in the table.

Use the port of $Y$ meeting $m$, with edge $mw$. It misses $q$,
since $P$ requires three distinct crossing ports, and misses $t$
for the same reason applied to $Q$. Include $w$ with the initial cut
of $P$. The second edge, if present, stays outside. At $w$ any one
blocker has at most two distinct ports available. Indeed on the
first two lines of the table two incidences belong to the same path
port, and on the last line only two incidences are free of $Y$.

The only old contact is the port of $Q$ at $m$. Thus its guard
must block, using two more ports at $w$. If this guard was already
retired we are done. Otherwise add its demand and $t$ and use $Q$.
The chosen port of $Y$ still avoids the cut. At most one incidence
remains at $w$ and at most one at $t$. This is a clear cut with
at least one demand still outside.

**Now every direct path has one contact at its middle and two at
its tip.**
No other demand path can end at any such middle $m$. Otherwise look
at the initial cut of that path. At its own middle at most two contacts
are available, so its blocker must meet $m$. A demand blocker would
need two distinct tips there by §2, whereas the two guard incidences
there belong to one path port. The only other possibility is $Y$.
But that would be a direct path with two contacts at its middle,
already excluded.

Take a direct path with middle $m$ and tip $t$. Choose a port of
$Y$ at $t$ and include the far end $w$ of its edge. The three
contacts are on distinct ports, so this port avoids the cut. A
background blocker has at most one incidence at $m$, none at $t$
and at most one at $w$. A demand blocker must therefore use the
partner path at $t$ and two other ports at $w$. Indeed there is no
other guard contact at $m$. A direct middle at $w$ could contribute
only one guard port by the preceding paragraph. Thus $w$ is another
paired tip and both paths there belong to the partner's guard.

Add the partner's demand and middle and use its path through $t$.
The chosen port of $Y$ misses that middle since the partner also
needs three different crossing ports. At $w$ nothing remains, and
at each of the two middles at most one incidence remains. This
again clears the cut. We have proved

$$f+e+b\le r-1.$$

In the one-board setting take every background label in the family.
Each of the $3a$ paths is a direct client or pays at a star, proving
the stated bound without any local enumeration.

## 5. Separating the projections

Now use the [simultaneous boards](TRIANGLE_MIXED.md) with $a$ ordinary
guards on board 0, $n$ on boards 1 and 2 together, at least four per
board. Allow $k$ arbitrary six-use extras of palette $\{1,2\}$ and
$x$ of palette $\{0\}$. First suppose the demand guards on board 0
give paths. This holds automatically on boards 1 and 2 by the
[monochromatic split argument](TRIANGLE_MONO.md#1-counting-a-second-client).

On board 0 reserve the family count for the $k$ mixed extras.
The other background labels are monochromatic projections of
ordinary guards. We can still use the [ordinary pair tests](TRIANGLE_MIXED.md#3-what-a-second-client-costs-on-board-0)
with the following checks.

1. An unchosen client cannot supply the blocking guard, by the
   no-retired-contact observation in §1 applied to the projected
   label being tested. Every other demand blocker needs five
   actual live incidences. The tests with at most three free slots
   cannot provide them. In the two four-slot tests use the union
   of both clients and the singleton joining their tips. The
   middles have no room and each tip has two free slots.
2. An ordinary double receiver therefore needs three incidences
   of one family label in a test. For a tight overlap with two
   ordinary blockers use the same union argument as before.
   A mixed blocker on a tight test takes all three slots.
   The original proof of disjoint reservations is local at the
   tested vertices and works separately for each family label.
   A star paid in §2 cannot meet a reservation here. Its fourth
   edge belongs to a label with a disjoint port, whereas a
   reservation requires an ordinary projection, all of whose
   nonempty ports are connected.

Write $F,E,B$ for the sums of $f,e,b$ over the family. In this
application $E$ counts ordinary double receivers and $B$ counts
exceptional paths on board 0. Summing gives

$$2F+3(E+B)\le12k,\qquad F+E+B\le5k.$$

For clarity, count the paths on all boards. The $a$ guards receive
at most $2a$ clients on boards 1 and 2. The $n$ guards receive
at most $n+E+d_X+d_Y$ clients in total, where the last two terms
count guards receiving on both other boards. Such a guard forces
a pair blocked by one extra of the indicated type, exactly as in
[the common-tip count](TRIANGLE_MIXED.md#5-counting-all-three-boards).
No such guard can also contribute to $E$. On boards 1 and 2 the
monochromatic extras receive $p$ clients with $p+d_X\le11x$.
The mixed extras receive $g$ with $g\le2k$ by the
[proper projection test](TRIANGLE_MONO.md#5-one-monochromatic-extra-and-one-mixed-extra)
and $2d_Y\le g$. Hence

$$3(a+n)\le 2a+n+5k+11x+3k,\qquad
  \boxed{a+2n\le 8k+11x}.$$

For one extra of each kind this gives $20\le19$, avoiding the
old equality calculation. The one-board theorem applies to any
family. This last three-board inequality uses the stated palettes.

## 6. Removing splits

Use the [split reduction](TRIANGLE_GROWTH.md#3-disjoint-edges).
As long as there is a split, some split has a background blocker
at its first neighbor. Suppress a blocker with a short port, removing
that label. Otherwise use the [two-vertex deletion](TRIANGLE_MIXED.md#1-three-demands-and-two-removed-vertices).
It eliminates one demand, replacing its guard and a six-edge
background label by two three-edge background labels. No other
demand is affected. The quantity $\sum_i(r_i-1)$ therefore decreases
by one. Ignore empty-port labels throughout.

After $s$ such deletions, if at least three demands remain and the
guards now give paths, the one-board bound gives

$$3a\le\sum_i(r_i-1)+2s$$

in terms of the original labels. On board 0 of §5 the ordinary
projections cannot support a split since they are monochromatic.
Only the original mixed labels can pay for two-vertex deletions,
so $s\le k$. With at least four demands remaining, use the new
singletons in the family. The family allowance falls to at most
$5k-s$. The other boards use the original projections, which give
at most $2a$ clients in all for the original board-0 guards even
with splits, by the proper projection test. Thus

$$a+2n\le8k+11x+2s.$$

There are also bounds without any assumption on how many demands survive.

* On one board starting with $a\ge4$, let $h$ count the original
  six-edge background labels. Each paid deletion uses a different
  such label, so $3a\le\sum_i(r_i-1)+2h$. Indeed if a deletion would
  leave fewer than three demands, $a\le h+2$, hence $h\ge2$ and
  $3a\le7h$. The full labels alone give this much on the right.
* For the three boards with $k\ge2$ we get **$a+2n\le10k+11x$**.
  If $a\ge k+4$ this follows from the preceding calculation.
  Otherwise the two monochromatic boards alone give
  $3n\le n+2a+2k+10x$ by the proper projection and ten-client
  bounds. Thus $a+2n\le5k+9+10x\le10k+11x$.

**Limit.** These are necessary inequalities. For example $a=4$,
$n=8$, $k=2$, $x=1$ satisfies the path count. This is only a
numerical example. We have neither a trapped board with these
parameters nor a proof excluding it. The general independent
selector case and Conjecture 12.1 remain open.

## 7. Verification

[TripleFamily.lean](../proofs/bk9-core/TripleFamily.lean) proves
the local counts for the fork and the star, the charge inequality,
the strict bound and the one-board and three-board arithmetic.
In particular, `Account.strict` derives the three vertex types
from the incidence data and rules them out given the two local
enlargement conditions `Relay` and `FromTip`. The latter encode
the necessary counts for blockers if the indicated cuts all fail.

The proof that an actual board supplies these conditions, the
five-incidence cut analysis and the identification of the reserved
vertices are mathematical arguments above. There is no exhaustive
search in the one-board result. Section 5 additionally relies on the
earlier finite projection tests.

    cd proofs/bk9-core
    lake env bash -c '
      set -eu
      work=$(mktemp -d)
      export LEAN_PATH="$work:$LEAN_PATH"
      for f in TripleMono TripleMixed TripleFamily; do
        lean -DwarningAsError=true -o "$work/$f.olean" "$f.lean"
      done'
