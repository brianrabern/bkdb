# Growing a cut

**One extra selector never suffices.** This includes both $2,2,1$ and
$2,2,2$, at every finite order. In fact a trap with independent selectors
needs **at least 102 retained rows and 52 triangles**. The argument also
covers arbitrarily many extra selectors if each has a port used at most
once. It uses no enumeration or prices.

## 1. One board

Consider a finite loopless multigraph of maximum degree four. Each
edge has a label and a port on that label. Each label has three ports,
with at most two edges per port. Count all edges in the degree bound,
before making any choices.

There are at least four *demands*. Each has its own distinct label,
its *guard*. On each port the guard has one edge from its demand and
a second edge missing the demand. These three first edges are the only
edges at that demand. All other labels are *background* labels.

**Cut lemma.** If every background label has a port with at most one
edge, we can choose a port per label so that the chosen edges disconnect
the demands.

Call a cut *clear* if every label has a port avoiding the cut. Otherwise
some label *blocks* it, with a crossing edge on every port. We seek a
clear cut with demands on both sides.

## 2. Growing the inside

First suppose every guard port is a path $dmt$ from its demand $d$
through a middle $m$ to a tip $t$. Start with one such path inside
and everything else outside. Retire its guard by choosing this port.
Whenever we retire a label, all edges of its chosen port are inside,
so we can enlarge the inside freely. Exactly the retired guards have
their demands inside.

Let $R$ count incidences of live labels inside, ignoring the demands
themselves. Initially $R\le 4+4-3=5$. Each blocker accounts for at
least three incidences, one per port.

* If a background label blocks, its short port has a single crossing
  edge. Retire the label and add the far end. We lose at least three
  incidences and gain at most three.
* If a guard blocks, some path meets the inside only at its tip.
  Otherwise all three middles are inside, costing six incidences.
  Retire the guard and add its demand and that middle. We lose at
  least three incidences and gain at most two.

Thus $R$ never increases and drops when we add a demand. At least
three demands start outside. By the time only two remain, $R\le4$.
The following observation lets us stop at that point even if a guard
blocks. Since each step retires a label, this proves the path case.

### The overlap

Suppose $R\le4$, at least two demands are outside, and a guard $h$
blocks. We can find a clear cut.

Indeed, try the second move above. If it fails to give a clear cut,
the new blocker needs three incidences. At most two come from the
new middle and at most one from the old inside. Hence both bounds
are tight. The guard $h$ spent exactly three incidences, so **all
three paths meet the inside only at their tips**.

Try each of the three middles separately. If none works, the same
label $k$ blocks all three enlargements, since it must use the one
remaining old incidence. It also takes both spare incidences at every
middle. In particular the three middles are distinct.

Choose a port of $k$ missing the old inside. On each enlargement $k$
has exactly three incidences and needs one per port. Thus our port
meets each of the three middles exactly once. It has at most two edges,
so one joins two middles. **Add just those two middles** and the
demand of $h$. Take the path through either middle at $h$ and the
chosen port at $k$. Its other edge misses the enlarged set. No further
live label touches the inside. This proves the observation.

## 3. Disjoint edges

Call a guard port *split* if its two edges are disjoint. Suppose the
lemma fails and choose a counterexample with as few background labels
as possible. Write a split port of $g$ as $dw,e$, with demand $d$.
The cut around $d,w$ is blocked by another label $h$, using all three
remaining incidences at $w$, one per port.

**If $h$ is a background label, suppress $w$.** Choose its single
edge $wu$ on a short port. Delete $h$ and replace $dw$ by $du$.
The vertex $u$ is not a demand. Its degree does not increase, and
every clear cut lifts by putting $w$ beside $u$. This contradicts
minimality. We allow $u$ to be an endpoint of $e$.

Thus every split port has a guard as its blocker. Here is the
[split argument](TRIANGLE_SATURATED.md#5-the-two-edges-at-the-boundary)
in this setting.

1. Write $y$ for the demand of $h$. If any edge of $h$ at $w$ were
   $yw$, add $y$ and choose that port. The second edge misses $w$
   since there is just one incidence per port there. The cut is clear.
   Thus all three **second** edges of $h$ meet $w$.
2. The same $h$ cannot serve two splits. Their vertices $w,w'$ would
   be distinct since each has only one incidence outside $h$. All
   three second edges of $h$ would then be $ww'$. Put $w,w'$ and
   their originating demands inside. Choose the indicated split ports
   (just one if the guard is the same) and any port at $h$. All
   incidences at $w,w'$ are accounted for, so the cut is clear.
3. At least two ports of $h$ are split. For a path $yq,qw$, put
   $d,w,y,q$ inside. Unless $e$ meets $q$, our two choices work and
   at most two incidences at $q$ are available to any further blocker.
   Hence $e$ meets every such middle. Two paths would have distinct
   middles $q,q'$ since a common middle has no room for $e$. Then
   $e=qq'$. Put both middles inside and choose either path. At most
   one spare incidence remains at each middle, again too few to block.

All these cuts leave demands outside. So $s$ split ports require $s$
distinct guards with at least $2s$ split ports between them. Hence
$s=0$, and §2 finishes the proof.

## 4. Three colors

On the [three boards](TRIANGLE_SLACK.md#1-the-boards), erase the edges
of the target color. Each of the two remaining colors contributes at
most two incidences per vertex. A guard for another target has a short
port on this board. Indeed its three first edges use both colors of
its own palette by the two-use bound at its demand, so at least one
first edge disappears.

A $2,2,1$ selector has a short port on **every** board. For $2,2,2$,
take as target any color used by the selector. Again a port becomes
short. The lemma applies on any board where all extra selectors have
a short port. In particular, we may have any number with at most five
uses each, and even some with six if those share a color.

## 5. Counting the selectors

In the [independent selector case](TRIANGLE_FREEDOM.md#2-a-cut-theorem-at-every-order)
a trap must keep the two relevant terminals connected for every choice,
for each target. Apply [terminal deletion and minimization](TRIANGLE_SATURATED.md#2-moving-the-demands)
separately on each board. This leaves at least four demands with distinct
guards, each port full. The argument allows the demands and guards to
change during minimization. We need no assumption about which labels
guard the original neighbors of the terminals.

Each surviving guard uses six rows and omits precisely its own target
color. Thus the three guard families are disjoint. The three terminal
guards use every color and lie outside these families.

By the cut lemma each reduced board also needs a **background** label
with two surviving edges on every port. It uses six rows and omits
this target. Hence it is neither a terminal guard nor a member of
either other guard family. A single such label cannot omit all three
colors. We need at least two further six-use selectors.

If the three terminal guards are full this gives $6(3+12+2)=102$
rows. Otherwise the [clean-port count](TRIANGLE_SATURATED.md#4-counting-all-three-colors)
gives at least one extra demand on some board, hence at least
$15+6(13+2)=105$ rows. In either case there are at least 17 selectors.
With $v$ stationary triangles and $p_i$ retained pairs of color $i$,
the rainbow row gives $2p_i+1\le2v$ separately for each color.
Thus $102\le\sum_i p_i\le3v-3$, giving $v\ge35$ and at least
**52 triangles** in all.

At equality there are exactly 17 selectors, each used six times, and
34 pairs of each color. The two extra selectors must have disjoint
color sets, so at least one is monochromatic. [Two monochromatic selectors](TRIANGLE_MONO.md)
rules out the case where both are monochromatic. The remaining
palettes are $\{0\},\{1,2\}$ up to renaming colors. Conjecture 12.1
remains open.

## 6. What Lean checks

[TripleGrowth.lean](../proofs/bk9-core/TripleGrowth.lean) proves the
path lemma in §2, including the overlap, and the three-board and
counting deductions given the path-board data. Run from the repository root.

    cd proofs/bk9-core
    lake env lean -DwarningAsError=true TripleGrowth.lean

In `Board` remove the demands and index them by their guards. A path
places a mark of weight two at its middle and one at its tip, on
different coordinates. For a background port give each edge its own
coordinate and mark both ends with weight one. A live port clears
the cut if each mark inside has a distinct mate inside on the same
coordinate. This puts both vertices of a live demand path outside.
A retired label needs one port wholly inside. `Light` allows a port
supported on at most two vertices, which includes every short port.

`Board.separate` uses `grow` and `overlap`. For `Scene.one_extra` and
`Scene.bounds`, `Scene.heavy` derives the six uses and the omitted target
from the projected edge counts and the support bound for short ports.
`Scene.common` proves that any target common to all full extras works.
The projection data, guard palettes, terminal data and stationary slot
bound are hypotheses.
The translation from rows, the split reduction in §3 and the assembly
of the reduced boards are paper arguments.
The numerical bound therefore has the status **argued**.
