# Who can refill a slot? (2026-12-16, continues README.md; everything here is *argued*)

Setting as in README.md: a (σ, c)-minimum (3,3,2)-partition of a 9-critical graph with Δ = 9, ω ≤ 5; move sequences
with each vertex moving at most once.

## Lemma 4 (one-for-one)

Let v be the active vertex and x ≠ v a vertex of a 3-part P_b that has exactly two neighbours in P_b − v, adjacent to
each other. Then x has at least two neighbours in P3 − v, and if it has exactly two they lie in the same component of
G[P3 − v].

*Proof.* Move x into P3, keeping v active. With ≤ 1 neighbour there the part stays bipartite and σ drops by ≥ 1.
With two neighbours in different components the part stays bipartite, σ is unchanged, and the number of components
drops by one (x's old component stays connected; two components of P3 − v merge). ∎

## Corollary 4.1 (club vertices next to an active cycle)

Let the active component be an odd cycle D of P3, and let x be a vertex of a K3 component of a 3-part with j ≥ 1
neighbours on D and e P3-neighbours off D. Then j + e ≥ 3 and (j, e) ≠ (2, 1). If (j, e) = (1, 2), the two
neighbours off D lie in one component of G[P3].

*Proof.* Any v ∈ D can be the active vertex; take v ∈ N(x) ∩ D and apply Lemma 4: j − 1 + e ≥ 2, and when it equals 2
the two remaining neighbours must share a component of P3 − v. A neighbour on D − v and one off D never do. ∎

So a club vertex with exactly two neighbours on the active cycle has at least four P3-neighbours.

## Corollary 4.2 (anatomy of a refill)

At time s let D be the active odd cycle, |D| ≥ 5, let y ∈ D leave, with cycle neighbours z, z′, and let x be the
first vertex to enter the leftover Z = D − y, at time t. Then, at time s:

1. x is in a K3 component of a 3-part, and stays in one (or in the active K4) until t. (Components of a 3-part change
   only when a vertex arrives, and an arrival joins a K3 full component, or when a vertex leaves the active K4.)
2. On D, x is adjacent to exactly z, z′ (**type A**) or exactly z, y, z′ (**type B**). In type A, x has at least two
   more P3-neighbours, all off D (Corollary 4.1).
3. Every P3-neighbour of x other than z, z′ leaves P3 before t, and no neighbour of x enters P3 before t.
4. Slot Lemma: x ~ y (so type B), or at least two neighbours of y enter P3 between s and t.

So a type A refill needs a cascade first: at least two other exits from P3 next to x, and two entries into P3 next to y.
A type B refill with no other P3-neighbour of x is the only one that can happen at once.

## Lemma 5 (two-for-two, for type B twins)

Let x be a type B refiller for the slot of y with no P3-neighbour other than z, y, z′, with |D| ≥ 5, and suppose y
leaves for a 3-part P_a other than x's part P_b. Then z and z′ each have exactly four neighbours in P_b.

*Proof.* Just after y leaves, take y (in the active K4) as the active vertex; x and y both have P3-neighbourhood
{z, z′}, and z ≁ z′. New partition: z active; x and y into P3 − z − z′, where they form a K2 component; z′ into
P_b − x. If z′ had only three neighbours in P_b it has two in P_b − x, so that part is 3-colourable, and
σ′ − σ = (−2 + 1) in P3 plus (−2 + 2) in P_b, which is −1. Symmetric for z. ∎

So in that case z and z′ have profile (4 in P_b, 3 in P_a, 2 in P3) at time s: each is joined to a K3 club of P_a.

## What this reduces Lemma 9′ (path clubs) to

Call a slot y of an active cycle *threatened* if some club vertex is of type A or B for it. If an unmoved y is not
threatened, exiting y leaves a path that is never entered again. So path clubs cause no exhaustion provided the
threats can be beaten: a strategy for choosing the exiter, plus a bound on type A cascades and on type B twins.

Checks with the existing static engine (`research/static/static.py`, options `unsafe`, `typeB`; facts F1–F6,
Lemma 6(a), Lemma 4, K6-free, d1-AT catalogue; depth 1 = base state plus every one-move state):

| Hypothesis on an active C5 (c0 the arrival) | Result |
| --- | --- |
| every unmoved slot c1..c4 is threatened (`OPTS=unsafe`) | consistent at depth 1: clean witness after 13 CEGAR rounds, three type A refillers and one type B |
| slot c2 has a type B refiller with no other P3-neighbour (`OPTS=typeB`) | consistent at depth 1: clean witness after 1 round. `lazy.py M=40 D=3 OPTS=typeB`: every round SAT, not converged after 11 rounds (7 min); inconclusive |

So neither threat is excluded by the one-move neighbourhood. The proof, if there is one, has to come from the
dynamics (the cascade in item 3–4) or from deeper structure.

## Open, in order of promise

1. **Type B twins.** x and y are interchangeable on the cycle (both adjacent to z, z′, and to each other). After the
   refill, y is a club vertex adjacent to z, x, z′: three consecutive vertices of the new cycle. Exhaustion needs this
   2k times around one cycle; look for a d1-choosable configuration among {x_i, y_i, their clubs, the cycle}.
2. **Type A cascades.** Each needs two exits next to x and two entries next to y. Try a potential that counts
   P3-neighbours of club vertices; Rabern's proof uses independence of the set of vertices moved out in between.
3. **Rabern's rule** (exiter not adjacent to the last arrival) removes ping-pong only in incomplete components; in a K4
   every mover is adjacent to the arrival. A substitute rule for K4 steps is needed: e.g. never send into a leftover
   if another unmoved member can go elsewhere.
