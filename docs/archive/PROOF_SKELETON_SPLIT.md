# Proof skeleton, route 2: two 4-colourable sides

Status, 22 December 2026: **a skeleton with open lines, not a proof.** The lines are taken from Chris's
candidate proof A353 v2 (`proofs/bk9-candidates/A353-v2.pdf`, 61 pages, prose). Each line carries a tag
saying what has been done to it here. The top frame is in Lean; nothing below line 5 is.

Route 1 is `docs/archive/PROOF_SKELETON.md` (split on the largest clique; Goal A and Goal B). The two routes prove
the same claim and share lines 1–3. Route 2 never splits on the largest clique.

Tags: **[Lean]** kernel-checked. **[quoted]** a published theorem, cited. **[computed]** tested by
enumeration, range stated. **[read]** read line by line, no gap found. **[open]** not checked by us.

## Definitions

As in route 1: graph, k-clique, k-colouring, H(G) ("every vertex has at most 9 neighbours and there is no
9-clique"). Further:

- A *side* is a set of vertices; G[S] is the graph on S with the edges of G inside S.
- A *witness* on a side S is a subgraph of G[S] that is not 4-colourable and is minimal with that property
  under deleting vertices and edges (a 5-critical graph).
- In a witness M of maximum degree 5, a *high* is a vertex of degree 5 and a *low* a vertex of degree 4.
  p(M) = 9·|V(M)| − 4·|E(M)|, which equals (number of lows) − (number of highs).
- A graph is *5-Ore* if it is K5 or arises from two smaller 5-Ore graphs by deleting an edge xy of one,
  splitting a vertex of the other into two vertices of positive degree, and identifying them with x and y.

## Claim

For every graph G: if H(G), then G has an 8-colouring.

## Proof

Written as a derivation: each line is a statement, with its justification in brackets. Indented lines are
inside a subproof. Sections of A353 v2 are given as Roman numerals.

1. Assume not: there is a graph G with H(G) and no 8-colouring. [assumption, for contradiction]
2. Let G be such a graph with the least number of vertices. [from 1, least number principle]
3. (a) H(G). (b) G has no 8-colouring. (c) Every graph with fewer vertices that satisfies H has an
   8-colouring. [from 2]
4. For every division of the vertices of G into two sides, at least one side is not 4-colourable.
   [from 3b, since two 4-colourable sides give an 8-colouring; **Lean**: `exists_bad_side`]
5. Local facts about G. [from 3; I–III]
   1. Every vertex outside an 8-clique has at most one neighbour in it. [**Lean**: `le_one_of_eight`]
   2. A vertex missing at least two members of a clique sees at most three of it. [read; 8-cliques in **Lean**]
   3. Two vertices that each see all but one member of a clique of order ≥ 5 miss the same member.
      [read; one computation checked]
   4. No triangle has more than 5 common neighbours. [**open**]
   5. The 6- and 7-cliques fall into classes of a fixed shape. [**open**]
6. Definitions. A *partial division* is two disjoint sides without 5-clique; the other vertices are *holes*.
   Its *cost* is 5 per hole, plus on each side the number of edges and of certain clique-tree components.
   [definition; IV]
7. There is a partial division of least cost with no holes; fix one, D₀, with the stated tie-breaks.
   [from 3c, 5, 6; IV–VI; **open**]
8. Definition. An *exchange* swaps a vertex of one side with a member of a 4-clique on the other side, at
   equal cost. A *state* is a division reachable from D₀ by exchanges, together with a set of vertices *set
   aside* on the active side. [definition; IV, VII]
9. For one of the two sides, call it H: at every state reachable by exchanges started on H, the side H minus
   the set-aside vertices is not 4-colourable. [by the subproof 9.1–9.5; VII]
   1. Assume not: started on H, the exchanges reach a state where H minus its set-aside vertices is
      4-colourable; and the same started on B. [assumption, for contradiction]
   2. The two sequences of exchanges commute. [from 5, 7; read, given 7]
   3. So one division has both properties at once. [from 9.1, 9.2]
   4. The set-aside vertices of each side can be coloured with the other side's four colours. [read, given 7]
   5. G has an 8-colouring, contradicting 3b. [from 9.3, 9.4]
10. Let 𝒮 be the set of states reachable on H that are maximal for the stated orderings. 𝒮 is not empty.
    Every state in 𝒮 has a *witness*: a subgraph of its side, not 4-colourable, minimal under deleting
    vertices and edges. [from 9; finiteness; VII–VIII]
11. For every state in 𝒮 and every witness M there:
    1. M is 5-critical and has maximum degree 5. [from 6, least cost; IV; **open**]
    2. 2·p(M) equals a sum of non-negative charges, one per vertex of M. [from 5, 7, 10; VIII; **open**]
    3. p(M) = 5 and M is 5-Ore, or p(M) ≤ 2. [from 11.1; **Kostochka–Yancey**, published]
    4. Not p(M) ≤ 2. [by the subproof; IX–XII]
       1. Assume p(M) ≤ 2. [assumption, for contradiction]
       2. The highs of M are grouped into cliques of order at most 4 with the listed contact
          conditions. [from 11.2; XII §§1–3; **open**]
       3. No 5-critical graph of maximum degree 5 that is not 5-Ore has such a grouping. [*static theorem*,
          a statement about graphs only; IX–XI; **open**]
       4. Contradiction. [from 11.4.2, 11.4.3]
    5. M is 5-Ore, and arises from K5 by low splits. [from 11.3, 11.4; XII §4; **open**; checked as a
       statement about 5-Ore graphs to order 17]
12. Choose a state S* in 𝒮 that minimises the number of *forbidden* vertices on H, for one fixed assignment of
    forbidden vertices. Let M be a witness at S*. [from 10; XIII, XV §§1–3; **open**]
13. Contract the triangles of M at its protected vertices; call the result N. N is a low-split graph whose
    highs form disjoint cliques of order at most 3. [from 11.5, 12; XIV, XV §1; **open**]
14. N has 5, 9, 13 or 17 vertices. [a statement about graphs only; **computed**: none at 21]
15. N has none of these orders. [from 12, 13, by cases; XIV, XV §§4–6; **open**; the text lists two graphs
    at 13 and at 17 where there are three]
16. Contradiction. [from 14, 15]
17. So the assumption in line 1 is false. ∎

**Logical form.** Lines 1–3 and 17 are the outer argument by contradiction on a least counterexample, as in
route 1. Line 4 turns "no 8-colouring" into "every division has a bad side". Line 9 is an inner argument by
contradiction that fixes a side. Lines 10 and 12 choose extremal objects from finite non-empty sets. Line 11
is universal over witnesses; lines 12–16 use one witness. The two statements that do not mention G at all
are 11.4.3 and 14.

## Where the weight is

- Lines 7, 9, 11.1 and 11.2 are one connected argument about a finite graph of states (A353 IV–VIII, about 25
  pages). Each cites invariants from the earlier ones. This is the part no test can reach.
- Line 11.4.3 is the cleanest target: an unconditional theorem about 5-critical graphs. It can be formalised,
  refereed or published on its own.
- Line 15 is where the one known inaccuracy sits.

## What a Lean proof needs that is not in Mathlib (to our knowledge)

Kostochka–Yancey for k = 5 with the equality case (line 11.3); Brooks' theorem; Kőnig's edge-colouring theorem
for bipartite multigraphs; integral flows. Hall's theorem is there. If line 11.3 is taken as a hypothesis the
Lean result is "Kostochka–Yancey implies the claim". Whether that counts as *proved* under the rule of
evidence is the owner's decision; as the rule stands it does not.

## How the two routes relate

- A proof of Goal S gives Goal A and Goal B for free (both are equivalent to the claim).
- Route 1's side lemmas are route 2's line 5: `le_one_of_eight`, `le_three_of_eight`, `eight_cliques_disjoint`.
- Route 1's sections 41–44 (pattern lemma, rotation, transversal theorems) are not used by route 2. Route 2
  replaces "one clique against the rest" by "two sides, each almost a union of 4-cliques", and replaces
  two-colour exchanges by exchanges between the sides.

## What the two routes have in common, and a possible synthesis (22 December; a proposal, nothing proved)

**The same mechanism under both.** A clique of G is flexible: its colours can be permuted. A vertex outside
the cliques is rigid. Both routes save a rigid vertex by borrowing a colour through a neighbouring clique.
- Route 1, sections 43–44: exchange two colours inside an 8-clique along an independent transversal
  (Theorem R).
- Route 2, line 9.4 and the exchanges of line 8: a high x on side H has four neighbours on side B forming a
  4-clique P; a member p of P with no other neighbour on B can take a colour of H's palette and hand its own
  to x. Swapping x and p between the sides is this recolouring.

**What route 2 has that route 1 lacks.**
- *The split lowers every vertex's excess by one.* In route 1 a vertex has 9 neighbours and 8 colours: it is
  locked when 7 colours show, with 2 neighbours to spare, and two-colour components are not paths (section
  42). After a least-cost split a vertex has at most 5 neighbours on its side and 4 colours. Those with 4 are
  in the position of Brooks' theorem and are handled by the Gallai-forest argument. Those with 5 have their
  other four neighbours forming a 4-clique across the split, so they are clique vertices. The rigid vertices
  of route 1 become easy, and the hard ones become clique vertices.
- *The split spreads colours by itself.* Goal A′ asks for a colouring in which no colour is seen by seven
  vertices of an 8-clique. With two palettes, a vertex of Q on side H only meets H's colours on its
  neighbours in H.
- *A global count for free.* Kostochka–Yancey bounds lows minus highs by 5, so highs, which are clique
  vertices, are at least nearly half of any witness. Route 1 has no counting step.

**What route 1 has that route 2 lacks.**
- Transversal theorems with the exact arithmetic of degree 9 (Theorem H: 3·3 − 1 = 8). Route 2 colours its
  groups by Kőnig's edge-colouring theorem and case analysis (IX–XI).
- A statement of what is left in one line (Goal A, Goal B, or "one colour class is light").

**A synthesised outline.**
1. Least counterexample G.
2. Least-cost division into two sides. Every vertex has at most 5 neighbours on its side; one with 5 has its
   four neighbours on the other side forming a 4-clique.
3. Some side has a 5-critical witness M of maximum degree 5 (frame, in Lean, plus line 2).
4. Kostochka–Yancey: lows minus highs is at most 5.
5. *Colouring theorem wanted:* a graph of maximum degree 5 whose highs are grouped into cliques as in line 2,
   and whose lows form a Gallai forest, is 4-colourable after at most one exchange across the split.
6. Contradiction.

Lines 1–4 are short. Line 5 is where A353 spends about 45 pages. Its non-Ore half is a static theorem. Its Ore
half cannot be static: the low-split graphs are 5-critical graphs of maximum degree 5 that satisfy the
grouping, so they must be removed by moving across the split, and A353 does this by following exchanges
around a finite graph of states until a counting contradiction appears.

**The missing idea for a short proof.** A quantity on divisions that strictly decreases under one well-chosen
exchange at an Ore witness. A353 uses recurrence (terminal components of the state graph) precisely because
it has no such quantity. With one, lines 7–9 and 12–15 of the derivation above would collapse into the
choice of a division minimising it.

## A shorter frame for the middle of the derivation (22 December, 13:20 PST; partly open)

Lines 6–11 above follow Chris's division (sides without 5-cliques, a cost with holes, a state graph). The
plain least-edges division reaches the same kind of object in fewer lines, at the price of one assumption.
Source: `docs/TOWARD_BK9.md` §47. Tags as above; *argued* = short proof written out, not in Lean.

| S | Line | By | Tag |
|---|---|---|---|
| S1 | Let (B, H) be a division of V with fewest edges inside the sides. | choice | — |
| S2 | Every vertex has at most 4 neighbours on its own side. | move one vertex | **Lean** (`BK9.Cut.own_le`) |
| S3 | Some side has a component that is a 5-clique (a *block*). | S2, Brooks, line 4 | argued (Brooks quoted) |
| S4 | If v has 4 neighbours on its side and degree 9, its neighbours across with 4 neighbours on their side have degree 9 and are pairwise adjacent. | three flips | **Lean** (`BK9.Cut.cross_adj`, `cross_degree`) |
| S5 | A connected graph with degrees ≤ 4 except a clique of degree-5 vertices is 4-colourable, or contains K5, or is C5[K2] minus a vertex, or is Γ. | Kostochka–Yancey; search | quoted + computed |
| S6 | **Assume exactly one block K.** Then each v ∈ K lies in a second 5-clique across the division, or the component of v in G[B + v] is one of the two graphs of S5. | S4, S5, line 4 | argued |
| S7 | In the second case the four degree-5 vertices each own a 4-clique component on the other side, and these are not all the same. | exchange; `le_one_of_eight` | argued (last step Lean) |
| S8 | Contradiction in the one-block case. | | **open** |
| S9 | Remove the assumption of S6 (several blocks). | Rabern's chain argument with exchanges | **open** |

What S1–S7 replace: the cost and the hole-free division (lines 6–7), the choice of the bad side (line 9),
the degree bound, charge identity and Kostochka–Yancey count for the witness (11.1–11.3), and the split into
Ore and non-Ore witnesses (11.4–11.5), for which S5 leaves two graphs. What they do not replace: line 10
onward for several blocks, and the final contradiction.

Added 13:45 PST: S2 and S4 are in Lean (`proofs/k7-minimum-additions/Cut.lean`, for every pair of budgets with
sum 8). For 7 + 1 colours the statement corresponding to S5 has no exceptional graph: the only blocking graph
is K8 (`docs/TOWARD_BK9.md` §48(b)); and without an 8-clique a single block is impossible there (§48(c)).

The same lemma S4 holds for the divisions with (7, 1) colours, where the blocks are 8-cliques and single
edges; that is route 1's setting. So the two skeletons are two members of one family
(`docs/TOWARD_BK9.md` §47(b)).

## Order of work

1. Close lines 14–15 on paper: list the three graphs at each order and treat each. Small, and it is the known
   defect.
2. Formalise 11.4.3 (static theorem). Self-contained.
3. Formalise 6 and 11.1 (cost, witness of maximum degree 5). Short; everything later needs it.
4. Independent line-by-line reading of 7, 9 and 11.2 while 2 and 3 proceed.
5. Decide how line 11.3 enters Lean.
