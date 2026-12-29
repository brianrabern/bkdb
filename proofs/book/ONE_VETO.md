# Colour one high last

[Lean proof](OneVeto.lean) · [Six contacts](SIX_CONTACTS.md) · [Dependency audit](CompareAudit.lean)

Suppose $G$ is 5-critical. Take **any** set $L$ of vertices of degree
four, and a vertex $x$ outside $L$. For a component $D$ of $G[L]$,
write $k_D$ for the number of neighbours of $x$ in $D$.

Say that $x$ *partly meets* $D$ if some two-connected set $B$ in $D$
has two vertices $i,j$ with no neighbours in $D-B$, and $x$ sees $i$
but misses $j$. Write $P$ for these components.

**Theorem.**
$$
\sum_{D\in P}(k_D-1)\le d_G(x)-4.
$$

In particular, a vertex of degree five can have a double contact in
at most one such component, and no triple contact there. For a low
triangle a double contact always qualifies. A high adjacent to the
whole triangle does not qualify.

**Proof.** Colour $G-x$ with four colours, then erase the colours on
$L$. Each component $D$ forbids at most $k_D$ colours at $x$. Indeed
we can restore its colouring unless we use one of the old colours of
vertices in the component adjacent to $x$.

If $D\in P$, it forbids **at most one**. To see this, give $x$ any
colour that blocks extension over $D$. The
[common list lemma](ContactMix.lean) says the colours seen outside
$L$ by $i$ and $j$ are the same set, with no repetitions in either
row. The row at $j$ is fixed. In the row at $i$ just one entry is
unknown. There is at most one way to fill it.

Together the components and the $d_G(x)-\sum_D k_D$ neighbours outside
$L$ must forbid all four colours, as different components can be
coloured independently. This proves the inequality. $\square$

## What equality means

Let $D$ be a connected set of lows partly met by $x$, with at least
two contacts and $d_G(x)\le5$. Take $L=D$. **Every** four-colouring
of $G-D-x$ gives distinct colours to the three remaining neighbours
of $x$. The fourth colour is the unique veto of $D$.

Indeed we can start with any such colouring. The one-veto argument
uses only the exterior colours. To cover the four colours we need
three distinct colours outside $D$ and one veto from $D$. Thus the
degree is five and there are exactly two contacts.

For example, let the rows of a low triangle be $xa,xb,cd$. In every
four-colouring after deletion, $a,b$ agree and $c,d$ have different
colours. One of $c,d$ has the colour of $a$ and the other has the
colour missing on the three remaining neighbours of $x$. This follows
by putting the unique veto at $x$ and reading the three rows.

This explains what can stop a greedy repair. At a double contact
there are exactly four possible sources of a veto. Criticality forces
all four to be effective in every exterior colouring. The count alone
does not rule out that equality case or control a high meeting every
vertex of a low triangle.
