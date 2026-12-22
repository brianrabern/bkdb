# Extending the exchange argument through five boundary edges

**Status — argued.** This note has not been checked in Lean.

The new [gap-two proof](GAP_TWO.md) uses just the local lemma below.
In that notation G is vertex-critical, x,y are nonadjacent degree-eight
vertices of M, and z is the unique neighbour of x on the independent side.
No minimum-order assumption is needed for the local lemma.

This is a paper argument following [Several blocks](SEVERAL_BLOCKS.md)
and [Three participants](THREE_PARTICIPANTS.md). It uses the numerical
bounds from the former and the cut lemma from the latter. The new local
step itself needs neither numerical bounds nor the cut lemma.

**Conclusion.** Under the minimum-order assumptions of Three participants,
in the K8-free, gap-two case with |G|>30, the extremal witness has
**b≥6, h≤8 and n≤18**. Here b counts edges in F from M to F−M, h is
the number of vertices of degree eight in M, and n is its order.
For orders 17 and 18 see [the next argument](LARGE_BOUNDARY.md).

## Local lemma

Keep the notation of §§3–5 of Several blocks. Let x,y be nonadjacent
vertices of degree eight in M and z the unique neighbour of x in I.
Set

    P = M−x,     Q = F−M,     F' = F−x+z,     a = |N_G(z)∩M|.

In F' the vertex z has a−1 neighbours in P and 9−a neighbours in Q.
There are precisely b edges between P and Q, since x was saturated in M.
Their P-ends are distinct highs of F, so **no three of those ends are
independent**. Also Δ(Q)≤7 by §4.

**If b≤5 then P+z is not 7-colourable.** Suppose it were.
Both P and Q are 7-colourable. In fact Q+z is 7-colourable too,
since F'−y is 7-colourable by §3 applied to the nonadjacent highs y,z
of F'. We will contradict non-colourability of F'.

Fix any 7-colourings of P and Q. Let C and D be the sets of colours
available at z from the P and Q sides respectively. Then

    |C| ≥ 8−a,        |D| ≥ a−2.

Every pair (c,d) in C×D must occur as the ordered colours on a P–Q
edge. Otherwise identify c and d for z and randomly match the other
six colours by a bijection. Edges using exactly one of c,d cannot
conflict, and the expected number of conflicts is at most b/6<1.
Thus |C||D|≤b. Choose colourings with both sets nonempty, which exist
by the assumed colourings of P+z and Q+z. It follows that

    max(1,8−a) · max(1,a−2) ≤ b ≤ 5.

For 1≤a≤9 this leaves only b=5 with a=3 or a=7.

* If a=7 then |D|≥5. Any one colour in C must occur on at least five
  P-ends, contradicting the independence bound of two.
* If a=3 then |C|≥5. Now **every** colouring of Q leaves at least one
  colour for z, since z has only six neighbours in Q. The pair count
  forces all five Q-ends to have the same colour in every colouring
  of Q, and that colour must be the unique one available at z.

In this last case, let W be the set of distinct Q-ends. Each w in W
has degree at most 7 minus its number of incidences with the cut, by
Δ(F) on Q. If W is a singleton, its vertex has degree at most two
in Q. It is not adjacent to z, since its colour is available there.
Recolour it alone while keeping the six neighbours of z fixed to
contradict the forced colour.

If |W|≥2, each w must have degree at least six in Q, or one could
recolour it alone to separate the ends. Thus all have degree six
and there are five distinct ends. Join any pair by an edge in Q.
The result has maximum degree at most seven and is not 7-colourable,
so by Brooks it contains K8, necessarily using the new edge. The pair
therefore have the same six neighbours in Q, forming a clique. Applying
this to all pairs gives a K6 adjacent to five further vertices, contrary
to Δ(Q)≤7. This proves the lemma.

## Reusing the earlier argument

Assume b≤5 for the extremal choice of §7, minimising n over all
gap-two independent sides and then maximising b. For every exchange
of the indicated kind the local lemma gives a witness inside P+z.
Since |P+z|=n it must use all of P+z by minimality of n. Its boundary
in F' is b+9−a. Maximality of b gives a=9. Thus we recover exactly
the two facts used after (5) in §§7–8.

1. Every such exchange gives another extremal witness on the exchanged
   vertex set with unchanged n and b.
2. The entering vertex has all nine neighbours in the old witness.

The containment applies to a witness chosen inside P+z. It need not
be asserted for every possible witness of F'. These two facts suffice
for all the exchange sequences. In particular the proof of §8 uses
no other restriction on b.

Now apply Three participants. Three initial independent vertices
entering would give a nontrivial cut of size at most eleven. At least
two enter by the independent high pair. For h≤9 two already give a
cut of size at most eleven, and for h≥10 the two-vertex case is excluded
by §8. So b≥6. Since h+b≤14 and 5n≤7h+40, we have h≤8 and n≤19.
At n=19 the inequalities would require h=8, contradicting n≡h modulo
two. Thus n≤18.

## Why the argument stops at six

At b=6 the expectation b/6 is no longer strictly below one. For example
six edges occupying a single row in the remaining six-by-six table can
prevent every bijection. The P-side independence bound excludes one
orientation but does not immediately exclude the other. The argument
has not ruled out all witnesses of order at most eighteen or larger
cost gaps.
