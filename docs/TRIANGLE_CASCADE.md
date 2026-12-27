# Change the fixed color at the neighbor

**Update.** [Returning along a branch](TRIANGLE_RETURN.md) now proves
repair at every finite order when every retained row has an independent
selector.

In the [independent selector problem](TRIANGLE_FREEDOM.md), a trap
requires **twelve distinct selectors using all three colors**, besides
the three terminal guards. Each of the twelve occurs at least five
times. In particular four full extras, with no other extras, cannot
suffice at any order. This rules out the [saturated case at 58
triangles](TRIANGLE_FIFTH.md#7-reductions-and-the-row-bound) without a charge count.

The point is to change the fixed color **between two adjacent
triangles**. We use the original rows. A statement about three
abstract boards with only the old fixed-color tests would be stronger
in a different direction and is not proved here.

## 1. Four rows at a terminal

There is one rainbow row $r$. Call its three triangles terminals.
Each other row has an agreeing pair on two stationary triangles.
Its third entry is on a selector, disjoint from the stationary
triangles, which include the terminals. Each port occurs at most
twice, counting $r$. Draw the agreeing pair as an edge of its common
color. Its label and port are those of the third entry. Keep parallel
edges separate.

We may set the selector permutations arbitrarily while the pairs
agree. With color $z$ fixed, the swap of the other two colors on a
set of stationary vertices is legal exactly when no crossing edge
of color different from $z$ has selector entry $z$. Such a swap is
a union of [component exchanges](TRIANGLE_SWITCHES.md). We call the
coloring trapped if no sequence of exchanges repairs $r$ while
preserving the other rows.

Let $T$ read 0 in $r$. To prevent the swap of 0 and 1 at $T$,
one selector must use all three ports on incident edges of colors
0 and 1. Otherwise put 2 at an unused port of each selector.
There is room for just one 0 and two 1s. The same argument with
1 fixed uses the same 0 edge. Thus one guard $G$ has the following
five edges at $T$, exhausting $T$.

| Port of $G$ | 0 | 1 | 2 |
| --- | --- | --- | --- |
| Pair colors at $T$ | 0 | 1, 2 | 1, 2 |

Any sixth edge of $G$ uses port 0. Its color is unrestricted.
The terminal guards are distinct. Indeed two terminals sharing a
guard would share at least four edges. For terminals reading 0 and
1 these would have to be one 0, one 1 and two 2s. The two 2s identify
the same two doubled ports at both terminals. The shared 0 would
then have to use both the remaining port and a doubled port.
Consequently no edge joins terminals.

## 2. Two ways to turn the neighbor

Take any one of the four edges on the doubled ports. Rename the
two nonzero colors and the two doubled ports so that this edge
$a=TD$ has color 1 and port 1. In both trials put 2 on port 1 of $G$.

**Together.** Swap 0 and 1 on $T,D$ together. On the chosen port
$a$ is internal and the other edge has color 2. A failure for every
choice on the other selectors requires some $H\ne G$ to meet $D$
on all three ports in colors 0 and 1. These edges have colors
$0,0,1$, since $a$ has used one 1. In particular no other 1 edge
of $G$ meets $D$. This also shows that the two 1 edges out of $T$
have different far ends. The same holds for its two 2 edges.

**One after the other.** First swap 1 and 2 at $D$, fixing 0.
Then swap 0 and 1 at $T$, fixing 2. On $a$ the entries, in the
order $T,D,G$, are

$$
(1,1,2)\quad\longrightarrow\quad(1,2,2)
       \quad\longrightarrow\quad(0,2,2).
$$

We can put 0 at port 0 or 2 of $G$ so that the first turn is safe.
Otherwise both ports meet $D$ in colors different from 0. Both
edges must be 2s by the first trial. The one at port 2 joins $T$
to $D$. Repeat the together trial on that edge, swapping 0 and 2.
It requires a further 2 at $D$ outside $G$, impossible.

Color the remaining port with 1. The second turn is safe
on $G$ too. On port 1 the color-2 edge retains a 2 at $T$.
On the other ports a color-0 edge keeps its end at $D$ unchanged
if it meets $D$, and a color-1 edge at $T$ other than $a$ misses
$D$. The color-2 edges do not change at $T$.

Thus to prevent the first turn, some selector other than $G$ must
cover all three ports at $D$ in colors $1,2,2$. It is **the same
$H$** as before, since only one 1 besides $a$ is available. The
five edges at $D$ other than $a$ now have precisely the terminal
pattern with 1 in place of 0. The unique 1 occupies one port and
each other port carries 0 and 2.

## 3. Twelve different guards

No terminal guard can be $H$. At most two of its four doubled
edges meet $D$, one of each color by the together trial. Its
remaining port supplies at most two more. Since $D$ has only one
edge outside $H$, the twelve doubled edges of the three terminals
have twelve distinct far ends.

Already these ends require $12\cdot5=60$ incidences of nonterminal
three-color selectors. Four full extras can supply at most
$4\cdot6\cdot2=48$. Ordinary guards on reduced boards use just
two colors, so they cannot help.

In fact suppose $D,D'$ have the same $H$. Their two sets of five
edges share at least four edges, all joining $D$ to $D'$. Two
fill one port of $H$. Put 2 there and on port 1 of $G$ as before.
Swap 0 and 1 on $T,D,D'$ together. The selected edges of $H$
are internal. The only active selected edge of $G$ is $a$.
The one edge at $D'$ outside $H$, if labeled differently from
$G$, can be avoided by choosing a different port of its label.
This repairs $r$.

## 4. Counting two generations

On the board erasing one color, start with the other two terminals.
Apply the [demand deletion rule](TRIANGLE_SATURATED.md#2-moving-the-demands)
to their guards. Each doubled port has just one surviving edge,
so we obtain four of the twelve far ends as demands. At each such
end the incoming edge has gone. Its five remaining edges have the
pattern proved in §2, with the incoming color in the single position.
The erased color differs from that color. Hence each of the two
doubled ports again has just one surviving edge. Delete these four
distinct guards in turn. Each deletion replaces one demand by at
least two. We now have at least eight demands on each board.

For clarity, a clean port moves a demand to its neighbor because
any clear cut after deletion lifts by putting the old demand beside
that neighbor. All the new demands are forced together by applying
this separately for each clean port. A repeated neighbor would have
lost two edges and have degree at most two, so its singleton cut
would be clear. With at least three demands no two are adjacent,
by the cut around both. The first two terminals have distinct guards.
An unprocessed far end retains all its guard edges, since the guards
are distinct and exhaust the remaining incidences there.

Let $m$ of the fifteen guards have only five uses. Each such guard
contributes at least one further demand on at least one board.
Its single port is clean too. A terminal guard is processed on two
boards, and each far guard is processed on the board retaining the
colors of its terminal and its incoming edge. These gains add.

Continue to [distinct full guards](TRIANGLE_SATURATED.md#3-what-survives-every-deletion)
without decreasing the number of demands. Across the boards at least
$24+m$ ordinary guards are needed, since their two-color palettes
identify their boards. This alone gives $90-m+6(24+m)\ge234$
retained rows. The [two-background lemma](TRIANGLE_STARS.md#1-the-three-palettes)
requires six omissions, hence at least three further full selectors.
None of the fifteen can supply an omission, and an ordinary guard
is full only on its own board, where it is a guard.

Thus the number $p$ of retained rows satisfies

$$p\ge90-m+6(24+m)+18=252+5m.$$

There are at least $15+24+3=42$ selectors. If there are $v$
stationary triangles, $6v\ge2p+3$ gives $v\ge85$. A trap therefore
needs **at least 127 triangles**. Conjecture 12.1 remains open.
Iterating the two turns would require controlling the earlier
guards as well, in particular a return to an earlier single port.

## Verification

[TripleCascade.lean](../proofs/bk9-core/TripleCascade.lean) starts
with normalized incidence data for the doubled rows. A view records
the edges at $T,D$, the distinguished row, the terminal port pattern
needed for the trials and the two-use bound at $D$. A family identifies
the views with common rows, labels, endpoints and colors up to renaming.

* `View.cascade` derives the five edges from failed simultaneous
  cuts and failure of the two consecutive turns. The latter test
  checks the actual row colors after each turn.
* `Family.five_extras` proves the incidence bound for twelve views.
  `Family.distinct_extras` proves the injection into three-color
  nonterminal selectors using the additional three-vertex cut test.
* `count` checks the arithmetic in §4 from the guard, omission,
  row and endpoint inequalities.

The translation from a trapped coloring to these tests and the
assembly of the demand deletions and omission bounds are paper
arguments. The 127 bound is not an end-to-end Lean theorem.

    cd proofs/bk9-core
    lake env lean -DwarningAsError=true TripleCascade.lean
