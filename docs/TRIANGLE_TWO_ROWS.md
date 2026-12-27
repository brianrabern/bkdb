# Turning the agreeing ends together

**Theorem.** In the [stationary row problem](TRIANGLE_BOUNDARY.md),
at most two mixed stationary rows always allow repair, in every finite
order. There is no limit on the number of monochromatic stationary rows.

Recall the hypotheses. Each row uses one port on each of three different
triangles. Each port is used at most twice, including in the unique
rainbow row $r$. Its three triangles, the terminals, are stationary.
Each other row either is stationary or has two agreeing stationary
entries and a selector. A mixed stationary row has colors $c,c,b$ with
$c\ne b$. We make component exchanges omitting $r$, keeping the other
rows good, until $r$ is good too.

By the [previous bound](TRIANGLE_BOUNDARY.md), only two mixed rows
marking exactly two terminals need consideration. Suppose repair fails.
Write $R,A,B$ for the terminals reading $0,1,2$. By the terminal
assignment, we can name the mixed rows $M_1,M_2$ so that $M_x$ marks
the terminal reading $x$ and omits color $x$. In particular $R$ is
unmarked. Record a **real mark** of color $b$ at each agreeing end of
$c,c,b$. Count marks with multiplicity.

The idea is to count the times an earlier selector can obstruct a
return as additional marks. When the count is tight the whole tree
collapses to $R$. In the last configuration, turning a terminal
together with its agreeing neighbor makes the obstruction disappear.

## 1. A mark for a lost choice

Use the [largest owner tree](TRIANGLE_RETURN.md#1-the-forest) rooted
at $R$, with distinct guards. A selector row is an edge between the
agreeing ends, labeled by the selector. With incoming color $a$, an
owner has one edge of color $a$ on the guard's single port and two
edges, one of each other color, on each doubled port. The possible
sixth edge $q$ of that guard is on its single port. All owners are
exhausted. No stationary row meets one. The original single edge goes
outside the tree, and $q$ misses the tree.

For each parent-child edge of color $b$, put a **virtual mark** of
color $b$ at the outside end $D$ of the parent's original single edge
**only if** $q$ also meets $D$ and its color differs from $b$.
Indeed, in the [return](TRIANGLE_RETURN.md#2-returning-to-the-root)
the parent turns $a$ to $b$. Only a turn fixing $b$ at $D$ could
cause trouble with these two contacts. Even that turn works when
$q$ reads $b$. Its stationary ends stay equal and the single port
can follow the parent from $a$ to $b$.

Let $d$ count doubled edges reaching $D$, and $m$ its total marks.
With $n$ owners and $l$ tree edges issuing no mark,

$$
\sum d=3n+1,\qquad \sum m=n+3-l.
$$

We use the [clear and direct tests](TRIANGLE_BOUNDARY.md#2-two-tests-with-a-prescribed-fixed-color)
at any fixed color $z$ avoiding the marks. At a terminal require also
that $z$ is its defect color. A selector edge is active if its color
differs from $z$.

* **Clear.** There is an active doubled edge, no label covers its
  three ports actively at $D$, and each has at most three active
  contacts there.
* **Direct.** An active doubled edge comes from an owner with
  incoming color different from $z$ and at most one active contact
  lies outside its guard.

Either test suffices. For Clear use the shallowest active doubled
edge. All earlier doubled contacts are inactive, so the single-port
check above is all that changes. For Direct a lone earlier active
doubled contact is handled as in the linked proof. In that case
any single contacts there are inactive. If the original single
edge meets $D$ inactively, its end there stays $a$ and either
$a$ or $b$ on the single port works. As usual combine consecutive
turns with the same fixed color.

## 2. Paying for the excess over the marks

We show that whenever $d>m$, one owner supplies at least two doubled
edges at $D$. Record one receipt at $D$ for the chosen pair,
or for all four edges in the heavy case. Except in the last
line of the table, the guard's sixth edge must meet $D$ and, for
a same-color pair, must have the other doubled color.

| $m$ | $d$ | Receipt |
|---|---|---|
| 1 | 2 | Same color |
| 2 | 3 | Either kind, at a nonterminal |
| 2 | 4 | All four edges of one owner, at a nonterminal (heavy) |

**No real mark.** If $d>0$, take a shallowest doubled parent.
Unless a strict ancestor issues a mark there along this path, every
turn lifts. The [two trials and repeated guard argument](TRIANGLE_RETURN.md#4-when-every-turn-lifts)
then extend the tree or repair the defect. In particular no root
double reaches such a vertex. If $d\ge4$, the two contacts of that
ancestor exhaust the remaining places, so the
[two choices](TRIANGLE_RETURN.md#3-when-an-ancestor-meets-the-end-twice)
give repair too. Thus $d\le3$.

**One mark.** For one real mark use the
[one-ban argument](TRIANGLE_BOUNDARY.md#3-one-ban-costs-at-most-two).
It uses only Clear and Direct and the singleton test. For a lone
virtual mark, the ancestor just found has no doubled edge at $D$
by minimal depth. Set aside its original single edge of color $c$
and treat it as a stationary occurrence of color $c$ banning the
child color $b$. This is valid for both tests. That guard meets
$D$ only on its single port. On the return path the two contacts
are handled together as in §1, and off the path we simply avoid
the single port when placing the fixed color. The same one-ban
argument therefore applies, with one fewer available $c$.

Write $x$ for the third color. We get $d\le2$. For $d=2$ recall
the [tight cases](TRIANGLE_BOUNDARY.md#4-why-equality-fails).

* At a nonterminal both doubles read $x$ on one guard. Fix $c$.
  If its owner reads $b$, at most one active contact outside the
  guard gives Direct, and two outside use both $b$'s, giving Clear.
  So the owner reads $c$. Clear now forces a $b$ on the single
  port, necessarily on $q$.
* A terminal here reads $x$. Fixing $x$ forces $c,b,b$ on all
  three ports of one guard with incoming color $x$. The singleton
  turn fixing $c$ forces $x,b,b$ across all three ports of the
  same guard. The $x$ uses the single port, so the two $b$'s
  are doubled and the $c$ is on $q$.

**Three doubles and two marks.** A terminal with one real and one
virtual mark has room for only two doubles, counting $r$ and the
two single contacts. With two real marks and three doubles it has
no other places. If it can fix its defect color, Clear works. If
that color is banned, at least one turn changing the defect color
is allowed. Three doubled edges cannot cover all ports of a label,
so the singleton turn works.

At a nonterminal fix a color $z$ avoiding both marks. Some double
is active. Failure of Clear gives a label covering all ports or
having four active contacts. It belongs to an owner, since the
three doubles and at least one stationary or original single
occurrence leave only two places for unused labels. It has an
active double and at most one active contact outside it. Direct
forces its incoming color to be $z$. The original single edge is
then inactive. Four active contacts would require three doubles
on two ports and $q$ on the third. Thus in either case all ports
are covered. Take a double from each doubled port. The active
single contact is $q$, and if the pair is constant the two-use
bound forces the other doubled color on $q$.

**Four or more.** With just one real mark, four doubles leave no
room for a virtual mark, so the one-mark argument applies. With
two real marks, four doubles exhaust a nonterminal and leave no
virtual marks. Fix an unmarked color. All single ports are clear,
so failure of Clear puts all four on one guard. The two stationary
occurrences must both read the incoming color of this owner.
Since $M_1,M_2$ omit 1 and 2 respectively, that color is 0. There
is at most one heavy vertex. This completes the table.

## 3. Why the root has no child

Let $p$ count receipts, $u$ owners supplying none, $j$ owners
supplying two, and $h$ heavy vertices. A heavy receipt exhausts
its owner. If an owner supplies two receipts, **both pairs mix
colors**. Otherwise the remaining two doubles are also constant,
of the opposite color, and the same sixth edge would need two
different colors. So both receipts cost two marks each at
nonterminals.

Put $M=n+3-l$. Counting the doubles, then the marks, gives

$$
p=n-u+j,\quad 3n+1\le M+p+h,\quad
p+2j+h\le M,\quad 4j+2h+2\le M.
$$

The last two marks in the final inequality are at the terminals.
In particular

$$
n+u+l\le2+j+h,\qquad n+2j+2l\le5.
$$

Suppose $n\ge2$. Then $j\le1$. If $j=1$, we need six marks,
so $n=3$ and $h=0$. If $j=0$, we have $n\le3$ and when $n=2$
we cannot have a heavy vertex. Its owner would read 0 and have
no child, whereas the only nonroot reads 1 or 2. Thus in every
case $u=l=0$.

So the root supplies a receipt and every parent-child edge issues a mark.
It cannot supply a heavy receipt. A constant pair uses up one
doubled color, so every child reads the other color. But the
sixth edge also reads that color, preventing the mark.

A mixed pair at $D$ requires **both real marks there**. Indeed,
the root cannot send doubles to a vertex without a real mark.
With only $M_x$ marking $D$, fix $x$ at $R,D$ and use the
root edge of the other doubled color. There are at most three
active contacts at $D$ because the stationary pair uses an
active place. Other labels can avoid their active ports. The
chosen doubled port has an internal edge and an inactive mate.
There is no earlier owner, so virtual marks are irrelevant here.
If $D$ is a terminal it must be the one reading $x$, since its
assigned mark is present. This would repair $r$.

But a mixed receipt also puts the sixth edge at $D$. Since the
root has a child and every mark is issued, its original single
edge also reaches $D$ and a virtual mark lands there. That makes
three marks where the table requires two. Thus $n=1$.

## 4. Where can the four doubles go?

Only the root is left. A singly marked terminal reading $x$
takes no double. Indeed the singleton test fixing its pair
color $c$ forces $x,b,b$ across the three ports of a label.
If a root double is active fixing $x$, the root turn in §3
works. If a double reads $x$, it must be the unique $x$ of
this label. At least one of the two $b$'s is then doubled too,
again giving the root turn.

Consider the other agreeing ends of $M_1,M_2$, besides their
assigned terminals. If distinct, each takes two doubles by §2.
Two nonterminals would require two constant receipts from the
root. There are two other possibilities.

* **One of these ends is a terminal**, say $B$. The nonterminal
  on $M_2$ takes both 2 edges. Its pair color is the root color
  0 and $q$ reads 1. Both 1 edges go to $B$. Fixing 2 at $R,B$
  works unless $M_1$ bans 2 there. In that case both stationary
  pairs at $B$ read 0. The singleton test fixing 0 needs $1,1,2$
  across the three ports of the root guard. There is no 2 left
  on it at $B$.
* **Both terminals receive both marks.** The two pair colors
  are 0. To see this, if a pair color is nonzero, say 2 on
  $M_1$, the pair colors differ because $M_2$ omits 2. At $A$
  one ban is 0. If the other is 1 the singleton turn fixing 2
  changes the defect and has at most two active selector contacts,
  since the pair on $M_2$ then reads 0. If the other ban is 0,
  the singleton turn fixing 2 is again available and the pair on
  $M_2$ reads 1. Both give repair. Now with both pairs 0 the
  singleton tests fixing 0 require $1,2,2$ at $A$ and $2,1,1$
  at $B$, all on the root guard because each terminal takes two
  doubles. The two remaining contacts must be the same sixth
  edge between $A,B$. This would give an even number of 1's,
  whereas the tests require three.

Thus the other ends coincide at a nonterminal $D$. It takes all
four doubles. The mixed rows, with their singleton entries last,
are

$$
(D,A,*)=(0,0,2),\qquad (D,B,*)=(0,0,1).
$$

## 5. Turn the agreeing ends together

The singleton test fixing 0 forces edges $1,2,2$ at $A$ on three
distinct ports of a label $H_A$. Similarly $B$ has $2,1,1$ on
$H_B$. Neither label is the root guard. The only remaining place
at either terminal is a 0. In particular the singleton entries of
the two mixed rows are outside $R,D,A,B$.

First try turning $A$ fixing 1, then $R,D$ together fixing 2.
The two mixed rows end as $(1,2,2)$ and $(1,0,1)$, and $r$ as
$(1,1,2)$. Of the six mixed-row entries, only the 0 of $A$ changes
in the first step, to 2. Monochromatic stationary rows are
safe since at most one entry changes.

On $H_A$ put 1 on the port carrying the 1 edge. The two 2 edges
are safe. If the spare 0 at $A$ is a selector edge this choice
also works unless it uses **that same port of that same label**.
A different free label simply avoids 1 there. On the single port
of the root guard put 2 if its original edge goes to $A$, and 0
otherwise. This covers even a spare 0 on its sixth edge. The four
doubles stay internal to $R,D$.

Try the symmetric move at $B$ as well. If neither works, $A$ has
its 0 and 1 on one port of $H_A$, and $B$ has its 0 and 2 on one
port of $H_B$. These cannot share a 0 edge. Its selector port would
then carry three rows.

**Turn $R,D,A$ together fixing 2. Then turn $B$ fixing 1.**
The first mixed row keeps its agreeing pair, now $1,1$. The
second has its 1 at $D$ agreeing with the singleton even when
$B$ moves. The defect goes from $(0,1,2)$ to $(1,0,2)$ to
$(1,0,0)$.

On the root guard keep 0 on the single port. At $H_A$ avoid 2
on the one port just identified, and at $H_B$ avoid 1 on its
specified port. Even on a common label these two restrictions are
compatible. A shared 1 or 2 edge changes at only one end. No other
stationary rows touch the moving vertices since they are exhausted.
This gives legal component exchanges and finishes the proof.

## 6. What Lean checks

[TripleTwoRows.lean](../proofs/bk9-core/TripleTwoRows.lean) imports
[TripleBoundary](../proofs/bk9-core/TripleBoundary.lean).

* `discount` and `root_turn` check the additional local color choices.
  `Site.Data.forced` extracts a receipt or a four-edge obstruction
  from failure of the two tests with at least three doubles.
* `unique_pair`, `root_impossible` and `single_owner` check the
  repeated-receipt restriction and the collapse to one owner on
  normalized finite data. The latter uses the local inequalities,
  tree totals, heavy-vertex restriction and root incidence data.
* `overlap`, `one_overlap` and `both_overlap` check the local
  restrictions in §4. The `Joint` lemmas check both schedules,
  the preliminary choices and the port bound. `Joint.repair`
  constructs simultaneous selector permutations for the blocked
  case and checks both stages, allowing shared labels and rows.

The translation of a system to the local tests, extraction of the
counting and overlap data, and assembly into component exchanges
are paper arguments. The theorem is not formalized end to end.
The next possible case has three mixed rows and at least one
marked terminal. [Turning connected groups of agreeing ends](TRIANGLE_GROUPS.md)
settles some of these cases. Conjecture 12.1 remains open.

    cd proofs/bk9-core
    lake env bash -c '
      set -eu
      work=$(mktemp -d)
      export LEAN_PATH="$work:$LEAN_PATH"
      for f in TripleCascade TripleReturn TripleBoundary TripleTwoRows; do
        lean -DwarningAsError=true -o "$work/$f.olean" "$f.lean"
      done'
