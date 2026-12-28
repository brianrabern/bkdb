# When a repair branches

In [the degree-list problem](CHASE.md) the blank follows a path.
Here a blank can genuinely split in two. The obstruction is easy to draw.
Each column is a vertex of a four-clique, and the entries are the colors
of its low neighbors. Put red in the blank.

    blank   red   red   red
            red   red   red

No single erasure elsewhere will make room for red. Erase both rows
of any one of the last three columns and we can put red there.

**Up to the possible second entry in the first column, this is the
only example.** In particular an unrestricted move never needs three
erasures. If some rows have to stay fixed, three can be necessary.
In either case, once a minimal set of rows has been erased, the choices
for filling those rows are independent at this clique.

The last section gives a test for putting two repairs together across
the *other* cliques. This is where the existence question in
[Conjecture 12.1](HIGH_CLIQUES.md) remains open.

## One blank

As in [the six-contact theorem](SIX_DOORS.md), a low row meets a
clique at most once, and each of its four ports has at most two rows.
A coloring of the rows is good at the clique if we can permute the
four colors on the ports so that each port avoids its rows.

Suppose filling a blank $x$ with $c$ spoils the clique. Beforehand
there was a legal permutation. It put $c$ on the port $i$ of $x$.
An exit is another row whose erasure restores feasibility.

**Lemma.** There is no exit if and only if each of the three other
ports has two rows of color $c$.

*Proof.* Assume no exit. Swap the color of $i$ with that of any
other port $j$ whose color is allowed at $i$. The only possible
conflicts are now at $j$. There must be two, both of color $c$.

At most one port $j$ was unavailable for this swap, owing to a second
row at $i$. Take another port $k$. Give $i$ the color of $k$, give
$k$ the color of $j$, and give $j$ color $c$. This works at $k$
because both its rows have color $c$. Again there must be two
conflicts at $j$. The converse follows since $c$ has nowhere to go
after any one erasure away from $x$. □

This also explains exactly what happens with seven contacts. The
first column must be single and all six other rows must agree.
At eight contacts the mate of $x$ has a color different from $c$.

## A minimal set of erasures

Start with any failed clique and allow changes on some specified
rows. Take an inclusion-minimal set $E$ among them whose erasure
suffices. Choose a permutation $\pi$ that works after erasure.

**Product rule.** With everything outside $E$ fixed, a new assignment
works if and only if every row of $E$ changes its color. The same
$\pi$ works for every such choice.

Indeed each erased row formerly had the color that $\pi$ puts on its
port. Otherwise we could put that row back. Conversely any successful
assignment leaving one of those rows unchanged would witness a smaller
erasure. □

Thus prescribing a different target color for each movable row does
not change the minimal sets. In particular we can find these sets by
taking the inclusion-minimal conflict sets of the 24 permutations.
The product rule itself works for any constraint specified by
witnesses that each forbid a single value at each row.

**Shape theorem.** If $|E|>1$, some color occurs at every port.
There are just two possibilities, up to names.

* Two equal entries at one port must both change.
* Two ports must change. Number them first and second. With stars
  on the entries to be changed, the board has the following form.

      a*  b*  a  a
      b   ?   b  b

  Here $a\ne b$. The question mark may be empty. If starred, it is
  another $b$. An unstarred entry there must differ from $b$.

In particular $|E|\le 3$. In the second case three ports see the same
pair. A repeated pair alone, with no color common to all four ports,
never forces a fork.

*Proof.* Index the colors by their ports under $\pi$. Draw an arrow
$i\to j$ when port $i$ can take the color of $j$ after erasure, with
$i\ne j$. Each port has an outgoing arrow since at least two colors
are available. No directed cycle can contain a touched port. Rotating
the colors along the cycle would let us restore its erased rows.

A sink strongly connected component therefore contains at least two
untouched ports. If two ports were touched, the other two form that
component. Neither can take either of the two touched colors, so both
see the pair $a,b$. Exchanging $a,b$ on the touched ports would
restore all the erased rows unless a surviving contact blocks the
swap. Call that contact $b$ on the first port. This gives the diagram.

If just one port was touched, both of its rows had the same color.
If another port lacked that color we could swap with it. □

For sharpness take the diagram with $a=0,b=1$ and a starred $1$
in the vacant position. The first two columns must use $0,1$ since
the other two consume $2,3$. The stationary $1$ forces the first
column to use $0$. All three stars must move. This can arise after
putting $1$ in a blank in the third column. With no restriction on
the moving rows, erasing the $1$ in the fourth column alone suffices.

## Following a target

Fix the starting blank at its target in a minimal repair. While the
current assignment differs from the target, some clique fails, since
otherwise the changes made so far would suffice. Choose **any** failed
clique. Erasing all remaining differences would work there. Take a
minimal subset and switch it to the target. The product rule permits
this and the shape theorem bounds the step by three rows. Continue.

Each differing row changes once. Other cliques may fail during this process,
including a clique repaired earlier. This is a schedule conditional
on having a target. It does not preserve a single live blank.

## Putting the branches together

Suppose a port needs two rows $x,y$ to avoid red. Remove the clique
and fix its permutation. Impose all its other restrictions on the
lists. Suppose we have two solutions of the remaining problem, $A$
meeting the requirement at $x$ and $D$ meeting the requirement at $y$.
How much of $A$ must we keep if we start by taking its answer at $x$?

Each solution specifies both the low colors and a permutation on each
remaining clique. In a given clique follow port $i$ to the port $j$
with $D(j)=A(i)$. This permutation splits into cycles. To use only
the two given colors at each port we must switch whole cycles.

Draw a directed link $u\to v$ between low rows whenever, in some clique,

* $A(u)$ conflicts with the $D$ color at the port of $u$, and
* $D(v)$ conflicts with the $A$ color at the port of $v$, and
* these ports belong to the same cycle.

**Splice test.** A set of rows can take their answers from $A$ and
the rest from $D$, using the given alternatives on ports, exactly
when no link leaves the set.

*Proof.* An outgoing link would require the same cycle to be taken
from both solutions. Conversely switch to $A$ precisely those cycles
requested by rows in the set through the first condition. No outside
row objects by the second condition. □

So take the rows reachable from $x$. If $y$ is outside, we have
combined the two repairs. A path obstructs this particular splice.
A third port coloring or a different pair of repairs could still work.

**Closest repairs.** Choose $A,D$ minimizing the number of low rows
where they differ. For **every** choice of witnessing clique
permutations and **each** differing row $v$, there is a directed walk

$$x \leadsto v \leadsto y.$$

Indeed if $x$ cannot reach $v$, taking $A$ only on the rows reachable
from $x$ gives a solution satisfying the first requirement closer to
$D$. If $v$ cannot reach $y$, taking $A$ on all rows unable to reach
$y$ gives a solution satisfying the second requirement closer to $A$.
Each link has differing rows at both ends. The walk may depend on $v$.

The same difference set also has the schedule above in either
direction. Starting from $D$, take $A(x)$ at $x$. Any proper subset
of the remaining changes that worked would give an answer at $x$
closer to $D$ than $A$ was. Reverse the roles to start at $y$.

**Application to a critical graph.** Take two contact edges of one
clique with distinct low ends $x,y$. Assume deleting either edge
permits a coloring but the whole graph is uncolorable. Color once
with each edge deleted and rename colors to agree on the clique.
Removing that clique gives exactly the two requirements above, with
possibly different forbidden colors. Thus for *each* such pair of
edges the closest repairs have the directed walks and both schedules.
This uses no assumption that their other low colors agree. For a
general residual problem the two individual solutions still need
to be justified.

## Checks

* [Fork.lean](../proofs/bk9-core/Fork.lean) proves `no_exit`,
  `Least.product`, `Least.shape`, `Shape.bound` and `schedule`.
  For the cycle step `mobile` uses Hall's theorem on a smallest
  nonempty set closed under the available colors.
* [Splice.lean](../proofs/bk9-core/Splice.lean) proves the splice
  test (`splice`, `forced`, `criterion`), `interval` and `from_end`
  for arbitrary unary requirements. The translation from edge
  deletion to those hypotheses is on paper.
* [fork.py](../research/blockers/fork.py) checks all 50,625 ordered
  boards of four multisets of size at most two. There are 2,638
  failures, including 64 with exactly one single erasure. Counting
  distinct rows even when their colors agree, the minimal sets have
  sizes one, two and three respectively 8,672, 2,456 and 144 times.
