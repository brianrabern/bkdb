# Reopening fourth-color choices

**Result.** The independent-low, four-clique case of
[Conjecture 12.1](HIGH_CLIQUES.md) holds through **55 cliques**.
A counterexample in this class would have at least 56 cliques
and 336 vertices. The previous minimum was [198](TRIANGLE_LEDGER.md).

There are two ways to revisit a choice. Inside the Hall argument
we can change the marks of several cliques without giving back
any of the decrease in deficiency (§1). We can also go back to
the original cover and change marks that were fixed in that
argument (§3). Neither result has a size restriction.

## Setup

Each high has two low neighbors. The highs induce $m$ disjoint
four-cliques, the lows are independent, and each low sees one
port in each of four distinct cliques. There are $2m$ lows.
A **cover** is a set $W$ of lows such that each clique has
a port with both neighbors in $W$. Such ports are allowed
as marks for color four. A clique with at least two allowed
ports is free, and the others are fixed. Write $F$ for the
number of free cliques. A clique is full if all four ports
are allowed.

Choose a cover with **as few full cliques as possible**. Break
ties by taking $|W|$ as small as possible. This order matters.
We can trade one old low for two new ones if doing so reduces
the number of full cliques.

No proper subset of $W$ is a cover, since taking a subset cannot
make any new clique full. This inclusion minimality suffices for
the previous Hall argument, which used a smallest cover.
Every choice of allowed marks still covers $W$. Thus each low
in $W$ has a fixed mark, since otherwise all free cliques could
avoid it simultaneously. Each low with exactly one fixed mark
supplies a row listing its remaining three ports. A row must
either receive another mark or see a repeated color. Assume
the graph cannot be colored, and as in [the previous proof](TRIANGLE_LEDGER.md#1-the-plan)
retain a minimal impossible family of rows, leaving the allowed
sets unchanged. In particular the incidence graph between rows
and fixed cliques is a forest.

There is one ordinary slot per clique, and an additional mark
slot per free clique. A row sees the three ordinary slots and
the mark slots where its port is allowed. Spending a mark
deletes all rows using the chosen port and removes that mark
slot. For a set $Y$ of current rows let
$$f(Y)=|Y|-|N(Y)|,$$
where $N(Y)$ is the set of slots it sees. The maximum of $f$ is
the Hall deficiency. The function is supermodular.

## 1. A simultaneous exchange

Let $D_0$ be the initial deficiency and $A_0$ its least maximizer.
There is a least maximizer since intersections of maximizers
are maximizers. Consider choices of $k$ distinct free cliques
and one allowed port in each, subject to two requirements.

1. The chosen ports each cover two rows of $A_0$, all $2k$ rows
   distinct.
2. The resulting deficiency is $D=D_0-k$.

This is the best possible decrease, since $A_0$ loses two rows
per mark but at least one slot per mark. Its surviving part
therefore still maximizes $f$. In particular the current least
maximizer $A$ is contained in that surviving part.

Maximize $k$. Among such choices maximize the number $w$ of
contacts of the deleted rows with spent cliques **other than**
the clique deleting the row. Write $w_i$ for the contribution
of the two rows deleted by spent clique $i$. We could optimize
this second quantity with the set of spent cliques held fixed.

No new mark on two rows of $A$ can now lower $D$, since it
would meet both requirements with $k+1$. Thus all the stop
lemmas of [the cumulative argument](TRIANGLE_LEDGER.md#3-the-cumulative-bound)
apply. They use only this absence of a strict decrease, irrespective
of the order in which we chose the marks.

**Exchange lemma.** At any set of $j$ spent cliques, propose
replacing the chosen ports by ports covering $2j$ distinct rows
$X$ of $A$. It suffices that
$$f(Y)\le D-|X|\qquad(Y\subseteq A\setminus X). \tag{1}$$
Then the exchange preserves the deficiency. Every new maximizer
contains all $2j$ restored rows.

Indeed, any current row set $Z$ avoiding $X$ satisfies
$$f(Z)\le f(Z\cap A)+f(Z\cup A)-f(A)\le D-|X|.$$
Changing the ports leaves the available slots unchanged. Any
new row set is obtained from such a $Z$ by adding at most $|X|$
restored rows. Thus the deficiency is at most $D$, with equality
requiring all the restored rows. The original lower bound
$D_0-k$ still applies. This proves the lemma.

In particular the sum of the proposed pairs' other contacts with
spent cliques cannot exceed the old sum over the same $j$ cliques.
This comparison is simultaneous because the set of spent cliques
has stayed the same.

Call a proper subset of $A$ tight if it has deficiency $D-1$.
If no tight set misses $x$ together with another row, then
**any** pair $x,y$ in $A$ satisfies (1). Otherwise a subset
missing both would be tight or would be a smaller maximizer.

## 2. The cost of the old pairs

Use the counts of [the previous proof](TRIANGLE_LEDGER.md#2-a-sequence-of-strict-decreases).
In $A$ there are $b$ cliques with both slots present, $a$ spent
cliques and $r$ other cliques. Thus $a\le k$ and
$$|A|=2b+r+a+D.$$
The contact bounds for these three classes are eight, six and
three, respectively. The previous argument gives $D\ge4$,
$a\ge5$ and at least $6D$ contacts of spent cliques in $A$.
We will prove
$$\boxed{9D+2a\le9k.} \tag{2}$$

Here are the details of the count. A row is clean if all its
contacts at two-slot cliques are on ports repeated in $A$.
Let $U$ be the clean rows $x$ for which no tight set misses
$x$ and another row. All contacts of $U$ are at one-slot cliques
by the [pair witness](TRIANGLE_MARRIAGE.md#3-when-no-pair-improves-the-deficiency).
Write $u=|U|$. Of the $r$ ordinary and $a$ spent cliques let
$r_0,a_0$ count those meeting $U$. Write $g_0,l_0$ for the
numbers of missing contacts in $A$ below the respective bounds
three and six on these cliques. Use $g_1,l_1$ for the corresponding
losses on those not meeting $U$.

We need a slight sharpening of the previous disjoint-slot count.
For each clean row outside $U$ take a largest tight set $Y$
missing that row and another row. Group rows making the same
choice into $X_Y$. By [the disjointness argument](TRIANGLE_LEDGER.md#3-the-cumulative-bound),
the slots $L_Y=N(X_Y)\setminus N(Y)$ are disjoint between
groups, avoid the slots at $U$, and consist of ordinary and
spent slots. If a group charges $r_Y,a_Y$ such slots with
losses $g_Y,l_Y$, then
$$3|X_Y|\le 3r_Y+3a_Y+3g_Y+l_Y. \tag{3}$$
Indeed, $|X_Y|\le r_Y+a_Y+1$, and the extra unit requires
$X_Y\cup Y=A$. Only this case with $g_Y=0$ needs checking.
All users of the charged slots are then in $X_Y$. The forest
observation gives $2r_Y<|X_Y|$, since each full ordinary slot
is fixed. As $|X_Y|\ge2$, we have $a_Y\ge1$. For $a_Y=1$,
$|X_Y|\le3$ gives $l_Y\ge3$. For $a_Y\ge2$, counting the
three contacts of each row gives
$$3r_Y+6a_Y-l_Y\le3|X_Y|=3r_Y+3a_Y+3,$$
so again $l_Y\ge3$. This proves (3).

There are at most $2b-3D+3a-g_0-g_1-l_0-l_1$ nonclean rows,
since every single contact at a two-slot clique leaves a use
empty. Sum (3), add $u$ and the nonclean rows, and compare with
$|A|$. This gives
$$u-r_0-a_0\ge Z,\qquad
Z=4D-3a+g_0+l_0+\tfrac23 l_1.$$
As $u\le r_0+2a_0$, we also have $a_0\ge Z$.

Let $h$ count rows of $U$ meeting at least two spent cliques.
At most $r_0+g_0$ rows of $U$ meet two or more ordinary cliques.
In fact, if $s$ of the $r_0$ ordinary cliques fall short of
three contacts, they touch at most $2s$ rows. Among the remaining
full ordinary cliques, the forest bounds the number of rows
having at least two neighbors there by $r_0-s$. Now $s\le g_0$.
Consequently
$$h\ge u-r_0-g_0\ge 2Z-g_0,\qquad
24D+6l_0+4l_1\le 3h+18a. \tag{4}$$

Each of these $h$ rows has at least two spent contacts. At a
spent clique $i$ meeting $U$, inspect an unmarked port. If only
one row of $A$ uses it, charge the occurrence to the missing
contact. If two use it and at least one is among the $h$, the
port is allowed and the exchange lemma applies. Each of the
counted rows at the port would contribute at least one other
spent contact. Their number is therefore at most $w_i$.
Summing over the three ports gives
$$2h\le l_0+3w.$$
Each of the $w$ contacts uses an unmarked port at a spent
clique and belongs to a deleted row. It follows that
$$w+6a-l_0-l_1\le6k.$$
Combine these two inequalities with (4) and $6D+l_0+l_1\le6a$
to obtain (2).

Since $a\ge5$, (2) implies $k\ge D+2$. In particular
$D_0=D+k\ge10$. Writing $b_0$ for the initial value of $b$,
the initial counts give
$$2b_0\ge3D_0,\qquad 2m\ge 2F+2b_0+D_0.$$
Thus $m\ge35$ even before we reopen any fixed marks.

## 3. Going back to a fixed mark

Say a fixed mark **anchors** a row if it is the unique fixed
mark covering the corresponding low. For each fixed mark anchoring
at least one row in $A_0$, choose one such row $x$ meeting as many
full cliques as possible. Let $L$ be the sum of these numbers over
the chosen rows. Let $T$ be the free cliques that are not full.

**Switch lemma.** $L\le |T|$.

*Proof.* For each chosen $x$, try each of the three alternative
ports of its anchor's clique, with ends $P$. The set
$$W'=(W\setminus\{x\})\cup P$$
is a cover. Indeed, every other fixed mark avoids $x$ and every
free clique has an allowed port avoiding $x$. The new port also
avoids $x$. We need no information about the other end of the
old mark.

Every full clique touching $x$ ceases to be full. By the first
minimum, at least as many cliques become full. Each gain belongs
to $T$, since a fixed clique has at least three distinct neighbors
outside $W$, one at each disallowed port. We added at most two lows.

For each member of $T$ choose one of its neighbors outside $W$.
Every switch making that clique full must add this low. Only
three other cliques touch the low, and at most one port in each
of them does. Thus across **all** the single switches this clique
can be gained at most three times. Each chosen row has three
alternatives, so $3L\le 3|T|$. Equality implies that every switch
preserves the number of full cliques. □

## 4. Counting the anchors

In this section use only the initial set $A_0$, and write
$d=D_0$. Of its $b_0$ double cliques let $p,q,z$ have four,
three, two allowed ports, respectively. Write $r$ for the
number of ordinary cliques here and $n=|A_0|$. A disallowed
port sees at most one covered low. Thus
$$n=2(p+q+z)+r+d,\qquad
3n+e=8p+7q+6z+3r,\qquad e\ge0.$$
In particular $2p+q=3d+e$.

The $p$ full double cliques have at least $8p-e$ contacts in
$A_0$. A fixed mark anchors at most two rows, so the chosen
rows account for at least half these contacts. Hence
$$8p-e\le 2L\le 2|T|\le 2(F-p).$$
Write $f=F-b_0$. Substituting for $q$ gives
$12p\le6d+3e+2z+2f$. As $n+2F\le2m$, we obtain
$$\boxed{6m\ge 33d+10z+3r+4f+9e.}$$
Since $d\ge10$, we have $m\ge55$.

## 5. Equality cannot persist

Suppose $m=55$. Then $d=10$, $z=r=f=e=0$, and equality throughout
forces $p=5$, $q=20$, $F=25$, $n=60$. Every one of the 30 fixed
marks anchors two rows of $A_0$, since there are only 60 ends.
Thus $W=A_0$, identifying rows with their lows. No unmarked port
of a fixed clique meets $W$, since $r=0$. All 25 free cliques meet
their bounds of eight or seven contacts, since $e=0$.

In particular **each clique has two, seven or eight neighbors in
the cover**. This conclusion holds for every cover optimal under
our two choices, since we can repeat the argument with that cover.

Now pick any fixed clique and try any alternative port with ends
$P$. Both ends are outside $W$. By equality in the switch lemma,
replacing the chosen end by $P$ preserves the number of full cliques.
We can drop the other end of the old mark too. Every free clique
has at least three allowed ports, so it can avoid both ends, and
no other fixed mark meets either. The smaller set is therefore a
cover. It cannot have more full cliques than the one-end switch,
so it still attains the first minimum. Its size is $|W|$, so it
attains the second minimum as well.

Any other previously fixed clique retains its two old neighbors
in this new cover. If it meets $P$, it now has three or four
neighbors in the cover, impossible. Hence each of the six outside
neighbors of any fixed clique belongs to no other fixed clique.
This would require $30\cdot6$ distinct lows outside $W$, where
there are just $110-60=50$. Thus $m\ge56$.

## Verification and limits

[TripleReopen.lean](../proofs/bk9-core/TripleReopen.lean) checks
the simultaneous exchange on finite slot neighborhoods, including
the local test and the mandatory restored rows. It also checks the
group estimate, the pressure and cost inequalities and the deduction
$d\ge10$ from their stated inputs.
[TripleFixed.lean](../proofs/bk9-core/TripleFixed.lean) checks the
avoidance and cover calculations, the double count over switches
on finite sets, the numerical inequalities and the intersection
and overlap arguments at equality.

These are partial formalizations. The graph-to-row reduction, the
selection of the optimizing plans and the interpretation of the
counts in the graph remain on paper. The bound uses the
[earlier density theorem and finite checks](TRIANGLE_LEDGER.md#verification-and-limits).
No larger instance search is needed. From `proofs/bk9-core` run

    work=$(mktemp -d)
    lake env lean -DwarningAsError=true -o "$work/TripleDeficit.olean" TripleDeficit.lean
    lake env bash -c 'LEAN_PATH="$1:$LEAN_PATH" lean -DwarningAsError=true TripleReopen.lean' bash "$work"
    lake env lean -DwarningAsError=true TripleFixed.lean

The general case is open. The one-end switch works even if the
other end is already covered by another fixed mark. At equality
we can drop both ends and stay optimal. With slack in the count,
a switch may increase the number of full cliques, or a free
clique with only two allowed ports may prevent dropping both
ends. We have no general way to continue the exchange in that case.
