# Breaking a path by moving the third entries

**Update.** [Returning along a branch](TRIANGLE_RETURN.md) now proves
repair at every finite order when every retained row has an independent
selector.

Take a coloring with just one rainbow row $r$. Each row reads a port
on each of three different triangles. A port occurs at most twice,
including its occurrence in $r$. The other rows must stay good throughout.
See [the three paths](TRIANGLE_EXCHANGES.md) for the exchange rule.

We have two results. The first gives a way to break a path when some
triangles can move independently. The second bounds how much freedom
is necessary in **any** trapped orbit, even when the triangles have
to move together. Neither requires a [two-row cut](TRIANGLE_CUTS.md).

[Removing saturated selectors](TRIANGLE_SATURATED.md) strengthens
the result when every retained row has a selector. Any trap in this
class needs at least 46 triangles, with four saturated selectors for
each of the three two-color sets.

## 1. Moving a link

In each retained row choose two entries that agree. Keep their triangles
and the three terminals of $r$ stationary for the moment. Call any
remaining triangle a *selector*. We may permute its colors as we like.
It occurs only as the third entry of rows whose other entries agree.
Each transposition is a legal single-component exchange, since no link
ever meets the selector. These choices are independent.

Fix a color $z$ and take any cut separating the two terminals of $r$
that do not read $z$. Consider a retained row whose chosen pair crosses
the cut and reads a color other than $z$. It contributes a crossing
link in $G_z$ exactly when its third entry reads $z$. Thus

* a stationary third entry reading $z$ blocks the cut;
* a selector blocks the cut if **each of its three ports** occurs
  as the third entry of such a row.

If neither happens, put $z$ at a clear port of each selector. The path
is broken. Exchange on the component of one terminal to repair $r$.
This takes at most one exchange per selector and one final exchange.
The argument applies even if many retained rows have no selector.

### What can block a single terminal?

Suppose a terminal reading $x$ has only selector-controlled crossing
rows for both choices $y,z$ of fixed color. If neither cut works, then
one selector controls exactly five rows at the terminal. The entries
below are the colors of the agreeing pairs, listed by selector port.

| First port | Second port | Third port |
| --- | --- | --- |
| $x$ | $y,z$ | $y,z$ |

Indeed, for target $z$ at most three rows can help, one reading $x$
and two reading $y$. All three are needed on distinct ports of one
selector. For target $y$ the same argument uses $x,z,z$. The unique
$x$ occurrence forces the same selector and the same first port.
This exhausts the terminal's five available occurrences.

## 2. A cut theorem at every order

Now suppose **each retained row has a selector**. For a given target
$z$, call a row active if the chosen pair reads a color other than $z$.
Think of it as an edge joining the two stationary triangles, labeled
by its selector and its selector port. Parallel edges are allowed.
Each vertex has degree at most four, since only two of its ports can
supply active edges. The two terminals in question have degree at most
three, since one use went to $r$.

**Theorem.** If for some $z$ every selector has a port occurring in at
most one active row, the defect can be repaired.

Here is the graph lemma behind the proof.

**Cut lemma.** For each selector choose one port occurring on at most
one edge. If every cut separating the two terminals is blocked, all
edges at both terminals have the same selector.

*Proof.* Start at one terminal $a$. Grow a set $A$ containing $a$ and
avoiding the other terminal $b$. Call a selector live if its chosen
port has an edge with at least one end outside $A$. A selector blocking
the cut is live.

Keep all incidences of live selectors in $A$ at one vertex $v$, with
at most three such incidences. Initially $A=\{a\}$ and $v=a$.
A blocker needs three different edges across the cut, so it takes
all three incidences. The edge on its chosen port runs from $v$ to
some $w$ outside. Adding $w$ kills the blocker, since this is the only
edge on its chosen port. No dead selector becomes live. At $w$ at
most three incidences remain, as the edge just used is dead.

Eventually $w=b$. Write $g$ for the last blocker. All edges at $b$
have label $g$ by applying the hypothesis to $\{b\}$ and using the
edge just traversed. If $v\ne a$, consider $\{v,b\}$. The chosen
edge of $g$ is internal, so $g$ cannot block. At most one edge at $v$
and none at $b$ have another label. This cut is clear, a contradiction.
Thus $v=a$ and all edges at $a$ also have label $g$. □

*Proof of the theorem.* Suppose no repair is possible. The five-row
pattern holds at all three terminals. **Different terminals must have
different selectors.** Otherwise their two sets of five rows share at
least four rows, since a selector has only six uses. At terminals
reading $x,y$, the common pairs can have colors $x,y,z$ at most
once, once and twice respectively. To share four rows they must
share both $z$ rows. These use exactly the two ports other than the
first port at each terminal. Thus the two first ports coincide. One
then has the single color $x$ there and the other the single color
$y$, so neither of these rows can be shared.

Apply the cut lemma for the specified $z$. The two terminals would
have the same selector, a contradiction. □

**Consequences.** In this class of systems a trap needs, for each color
$z$, a selector used six times whose six pair colors all avoid $z$.
A single selector cannot do this for all three colors. None of the
three terminal selectors can do it even for one color, since its five
rows already use all three. Thus there are at least two further
saturated selectors. In particular the theorem settles the case with
at most one saturated selector at every order.

A trap here needs at least $3\cdot5+2\cdot6=27$ retained rows.
They need at least five selectors and at least
$\lceil(2\cdot27+3)/6\rceil=10$ stationary triangles, giving **at
least 15 triangles**. This bound uses the selector hypothesis. It
does not change the general six-triangle check.

### An example where the terminal test fails

Use indices modulo three. The terminals $T_i$ read $i$ in the defect.
Use three other stationary triangles $P_i$ and three selectors $D_i$.
Name each port by its original color. For each $i$ take the following
five rows, the last two for both $j\ne i$.

$$
(T_i[i],P_i[i],D_i[i]),\quad
(T_i[j],P_i[j],D_i[i+1]),\quad
(T_i[j],P_{i+1}[j],D_i[i+2]).
$$

All three initial paths exist. Every terminal has the five-row pattern.
The smallest cut crosses four retained rows. Exchange 0 and 2 on $D_1$
alone. Now $T_1$ and $T_2$ are separated in $G_0$. Exchange 1 and 2
on the component of $T_1$. The [example check](../research/blockers/triangle_steer.py)
verifies the port counts, all 255 nontrivial cuts up to complementation,
the three paths, the terminal obstructions and the repair.

## 3. How much freedom is necessary in general?

A port can change somewhere in the orbit even when its triangle can
never move alone. To include these cases, normalize the reachable
colorings of a trap so that $r$ always reads $0,1,2$ in order.
Let $k_v$ count the different permutations seen at triangle $v$.
As in [the fixed-port count](TRIANGLE_PINS.md), let $t$ count triangles,
$p$ retained rows, and $D=2t-p-1$.

**Proposition.** Every trapped orbit satisfies

$$10t+6D\le 15+4\sum_v k_v.$$

A rigid triangle has $k_v=1$ and a triangle with one fixed port has
$k_v=2$. The projection of the orbit on one triangle is connected by
transpositions, so a triangle without a fixed port has $3\le k_v\le6$.
Writing $R$ for the number of rigid triangles gives

$$2t+4R+6D\le15+4\sum_{k_v\ge3}(k_v-2).$$

The previous bound charged 20 per triangle without a fixed port.
The new charges are 4, 8, 12 and 16. For example, if only one triangle
has no fixed port and it reaches just three permutations, ten or more
triangles are impossible in a trap.

### Restricting the orbit

A *box* $B$ is the nonempty subset obtained by prescribing a list of
allowed permutations at each triangle. Write $k_v(B)$ for the number
actually seen in $B$. At $f\in B$ let $e_B(f)$ count single-component
switches on nonroot components leaving $B$. For each fixed color the
root is the component containing the other two terminals. Switching a
nonroot component preserves the normalization. Distinct such switches
give distinct resulting colorings.

We prove the stronger assertion that **every box contains a state** with

$$10t+6D\le15+4\left(2e_B(f)+\sum_v k_v(B)\right). \tag{1}$$

First suppose at every triangle we see at most one even and one odd
permutation. Each triangle is rigid in this box or has two settings
differing by a transposition. Write $R_B$ for the number rigid.
Repeat the [fixed-port argument](TRIANGLE_PINS.md), setting aside the
three root components and the $e_B(f)$ components whose switches leave
the box. Each remaining component consists entirely of two-setting
triangles whose transposition fixes the color of this graph. Choose
one representative in each, and let $q$ count unchosen two-setting
triangles. With $M$ monochromatic retained rows the component count gives

$$3t-p+M\le3+e_B(f)+t-R_B-q.$$

The single and double switches used in the row count are still
permutations of the box. The graph for their fixed color is unchanged,
and on disjoint components the two switches stay in the box together
if each does separately. Thus if $m_s$ counts the moving entries
in row $s$, the same local estimate gives

$$3p+3\le\sum_s m_s+2t+4R_B,\qquad
\sum_s m_s\le p+8\mathbb E(M+q).$$

Substitution yields $2t+4R_B+6D\le15+8\mathbb E e_B$. Now
$\sum k_v(B)=2t-R_B$, proving (1) at some state.

### The parity argument

Restrict one triangle at a time. Suppose it currently has $k$
permutations. A switch changing it goes to the opposite parity, and
at a given state there is **at most one switch to each new local
permutation**. The change determines the transposition, hence the
fixed color and the component containing that triangle.

* If the two parity classes have different sizes, keep just one
  permutation on the larger side. This costs at most $(k-1)/2$ new
  exits at any surviving state and saves $k-1$ local values.
* If they balance, keep one from each side. At most $k/2-1$ exits
  are added and $k-2$ values are saved.

In either case $2e_B(f)+\sum k_v(B)$ cannot increase at any surviving
state. Other triangles can lose settings as well. Finish with the
two-setting case above. This proves (1) and hence the proposition.

**A consequence for correlated triangles.** Fix the permutations of
$b$ triangles in any attainable way. If every other triangle now has
at most two settings, each state has at most $3b$ exits and the sum
of the support sizes is at most $2t-b$. Thus

$$2t+6D\le15+20b.$$

So even a large number of triangles without fixed ports cannot sustain
a trap if their extra settings disappear on fixing too few triangles.

## 4. Verification and limits

* [TripleSteer.lean](../proofs/bk9-core/TripleSteer.lean) constructs
  the actual exchanges from a clear cut, proves the blocking condition
  when all relevant third entries can move, and proves the five-row
  incidence pattern given the two covers and port capacities.
* [TripleGuard.lean](../proofs/bk9-core/TripleGuard.lean) proves the
  cut lemma for a labeled multigraph, including the last two-vertex cut.
  The translation to this graph, the distinctness of the terminal
  selectors and the 15-triangle consequence are paper arguments.
* [TripleFreedom.lean](../proofs/bk9-core/TripleFreedom.lean) proves
  the parity restriction, constructs the switch relation on actual
  triangle colorings, and proves (1), the global bound and the
  conditional bound given the narrow-box certificates. These supply
  local switch witnesses, roots, marked triangles and port incidences
  as in [TriplePins.lean](../proofs/bk9-core/TriplePins.lean).
  Constructing those certificates from a trap is the argument above.

The general problem remains open. A triangle with no fixed port need
not be independently movable. Even in the selector case we have not
excluded all saturated selectors with two active edges on every port.

    python3 research/blockers/triangle_steer.py
    cd proofs/bk9-core
    lake env bash -c '
      set -eu
      work=$(mktemp -d)
      export LEAN_PATH="$work:$LEAN_PATH"
      for f in TripleKempe TriplePins TripleFreedom TripleSteer TripleGuard; do
        lean -DwarningAsError=true -o "$work/$f.olean" "$f.lean"
      done'
