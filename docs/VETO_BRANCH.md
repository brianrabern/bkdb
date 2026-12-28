# Where a veto chain must branch

Suppose a row can change color. We follow the effect back along
a chain of [vetoes](VETO.md). How can a veto stand when one of
the rows supporting it drops out?

* **It had at least two supports before the change.** A sole
  support survives any one change elsewhere that keeps the objection
  and creates no wall there.
* **If the forbidden color stays the same, some support survives.**
  The surviving support may differ from the one on our chain.
* **At a wall panel, losing every old support requires a swap.**
  Two outside cliques exchange the colors they forbid. The edited
  row and the panel row meet both cliques, on the same port in
  exactly one.

These rules hold at every order. Counting with the first one gives a
repair through 37 four-cliques. Letting a row copy its mate improves
the bound to **39**. This is a reconfiguration result starting with
one rainbow in the fully occupied case. We allow at most one rainbow
at a time and at most two exceptional rows per [switch](WIDTH.md).
The earlier bound of 56 cliques on the minimum order of a possible
[counterexample to colorability](HIGH_CLIQUES.md) concerns a different
question.

## 1. One support

Use the [low-row formulation](VETO.md#count-the-sixth-row-too).
A clique objects at $x$ if assigning some color to $x$ would either
destroy liveness there or create a wall there. Else $x$ is free
there. For a nonwall clique $q$ objecting at $x$, call $v$ a
*support* if $v$ is colored, free there, and every change at $v$
makes $x$ free there. Write $x\xrightarrow{q}v$.

Suppose there is just one support. The objection cannot be a
threat to complete a wall, since all five matching entries would
support it. Thus the port of $x$ is fixed to a color $a$. By
[transfer](RAINBOW.md#where-can-the-blank-go) each movable port
sees $a$. Every single occurrence there is a support. With two
fixed ports there would be at least two such occurrences. With
just one fixed port, the other three must therefore look like this,
up to order, with the star allowed to be blank.

    a   a   a
    *   a   a

The first $a$ is the unique support. Change any other row, keeping
the clique live, outside the walls, and still objecting at $x$.
All three ports still see $a$, so the original port stays fixed.
The star cannot become $a$, since that would create a wall.
And the first port in the display cannot become fixed to a second
color $b$. Both of the other displayed ports would then be movable
and have to see $b$. One edit cannot do that. Thus the original
support still works.

This proves the first claim and strengthens the
[first lost link](VETO.md#what-happens-when-a-chain-crosses-itself)
argument. There was already another choice when we set out.

## 2. Keeping the veto color

Suppose $q$ forbids $a$ at $x$ before and after changing $y\ne x$.
If $x$ is exceptional on a near wall at either end, none of its
five matching entries can be $y$. Changing one would have removed
the objection. Thus the same near wall works in both states.

Otherwise every legal permutation puts $a$ at the port of $x$ in
both states. Mark every single occurrence of $a$ at a movable port.
There is at least one. With just one mark the argument in §1
applies directly, since only the number of marks was used there.

Suppose there are two or more marks. None is $y$, as changing a
marked entry removes the objection. If only the original port is
fixed afterwards, at most one mark acquires a mate of color $a$.
If a second port becomes fixed, at most one mark lies there. The
two remaining movable ports must each see both fixed colors, so
every mark on them is still single. Either way some mark survives.

## 3. Changing the veto color

Here is the reason the direction of a change matters. Suppose
$x$ is colored and $q$ switches its veto there from $a$ to $b$.
A near wall cannot explain either veto, by the same five-entry
argument. The port of $x$ is fixed first to $a$, then to $b$.

**No legal permutation survives.** So $y$ also meets $q$. Every
old permutation puts the new color of $y$ on its port, and every
new permutation puts the old color of $y$ there. In particular if
$x,y$ share a port, then $y$ changes **from $b$ to $a$**.

Suppose they use distinct ports. Both are fixed, so the remaining
two ports are movable in each state. Each must see both fixed colors.
Their entries stayed put. Consequently the two fixed colors are the
same unordered pair before and after, and $y$ changes **from $a$ to
$b$**.

Now let $x$ lie on an unchanged wall panel at a trapped minimum.
Its three outside cliques forbid the three alternative colors in
some order. If a nonwall clique loses all its old supports, §2
forces a change of veto. Another clique must change too. All
changes are between the two colors of $y$, so exactly two vetoes
are exchanged, in opposite directions. Precisely one of the two
cliques has $x,y$ on the same port. In particular **if any two
rows meet at most one common clique, some support always survives
at each nonwall objection of a panel row**.

### A local swap really can occur

Each column is one port. The top left entry is $x$, colored 3.
The bracketed entry is $y$, changing from 2 to 1.

    Q before         Q after          R before         R after
     3  3  2  2       3  3  2  2       3  3  2  2       3  3  2  2
     3 [2] 1  1       3 [1] 1  1      [2] 3  1  1      [1] 3  1  1

At $Q$ the veto changes from 2 to 1. Its supports are first
the two 2s in the last two columns, then the two 1s there.
At $R$ the veto changes from 1 to 2, with all four entries
in the last two columns supporting it throughout.
[The example check](../research/blockers/veto_swap.py) tests
the permutations and all individual changes directly. This is
a local configuration. We do not know that it occurs in a trap.

## 4. Counting twice

Write $m$ for the number of four-cliques, $w$ for the number of
walls at a trapped minimum, $A$ for the number of objections at roots
(the blank and wall panels), and $T$ for all objections. Recall

$$w\ge2,\qquad A\ge4+18w,\qquad T+2w\le4m.$$

Call any tight nonroot row free at one of its four cliques a
*helper*. Tight means at least three objections, so the free
clique is unique. Let $B$ count helpers and $D$ count those
serving as the unique support of some root objection. In particular
$T\ge A+3B$.

**Every support of a row counted in $D$ is itself a helper.**
Indeed let $x\xrightarrow{q}v\xrightarrow{r}y$ start at a root,
with $v$ unique at the first step. If $y$ were loose, recolor it,
keeping the walls. It is outside the roots. At the new minimum
$q$ must still object at $x$. By §1 the first link survives, so
$v$ is still a tight support of a root. But $v$ is now free at
both $q$ and $r$, a contradiction.

At one clique count the objections at roots ($a$) and those at
roots or rows of $D$ ($p$). Let $h$ count helpers free there,
$d$ those in $D$ free there. Then

$$a+p\le2h+2d+4\mathbf1_{\text{wall}}.$$

At a wall $p\le2$. Elsewhere each distinct end of a link from
those $p$ objections counts in $h$. Unless there is just one end,
there are at least $p$ of them. Indeed a near-wall exception gives
five, one fixed port serves at most two rows, and two fixed ports
each serving a row give four distinct ends. In the one-end case
$p\le2$. If $a>0$ the sole end counts in $d$ too. This proves
the inequality.

Summing gives $2A+3D\le2B+2D+4w$, hence

$$B\ge A-2w,\qquad 4m\ge T+2w\ge4A-4w\ge16+68w.$$

Thus $m\ge38$.

## 5. Copying a mate

Among trapped minima on the given network, minimize $T$. Let $Z$
count rows free at all four cliques. Every such row is colored.
It cannot meet a wall. Panel rows have three objections, and
the omitted port must avoid the wall color on its rows.

Every row counted in $Z$ meets a clique with fewer than four
objections. Otherwise choose one of its cliques. With four
objections there are exactly two fixed ports and all their rows
face objections. Our row lies on a movable port. Both fixed colors
must occur there, so its mate has a different color. Copy that
color. The move is legal, keeps the walls, and leaves our row
free everywhere since its own options depend only on the other
entries and the wall set. Now this clique cannot have four
objections. No incident clique could gain one, contradicting
minimality.

A nonwall clique with $t<4$ objections has at most $8-t\le5(4-t)$
free entries. Summing and accounting for the two units already
reserved at each wall gives

$$Z\le5(4m-2w-T).$$

There are $2m$ rows. Each outside $Z$ contributes at least one
objection, and each of the $1+6w$ roots and $B$ helpers contributes
at least two more. Thus

$$2m+2(1+6w+B)\le Z+T.$$

Combining the last two inequalities with §4 gives
$18m\ge74+318w\ge710$, so $m\ge40$.

## What remains

[The Kempe argument](WALL_KEMPE.md) now excludes the swap in §3
for every recoloring of a support between trapped minima. A common
support across one change may lead to a different chain. We still
need to carry a release back to a panel. The general repair problem
and Conjecture 12.1 remain open.

The Lean statements are in the namespace `Reopen.Door`.

* [VetoBranch.lean](../proofs/bk9-core/VetoBranch.lean) proves
  `uniquePersists`, `branches`, `secondCharge` and `branchBound`.
* [VetoTurn.lean](../proofs/bk9-core/VetoTurn.lean) proves
  `direction`, `commonSupport` and `panelSwap`.
* [VetoCopy.lean](../proofs/bk9-core/VetoCopy.lean) proves
  `copy`, `copyBound` and `through39`.
