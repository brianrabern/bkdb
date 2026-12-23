# Brooks' theorem

The three Lean files here are copied from [brianrabern/BrooksLean](https://github.com/brianrabern/BrooksLean)
at commit `1d99005` (Apache-2.0), a formalisation of Brooks' theorem following Landon Rabern's inductive proof.
One line of `OddCycle.lean` is adapted to the Mathlib version of this package and marked there.

    theorem SimpleGraph.brooks (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
        (h : ¬ G.Colorable G.maxDegree) :
        ¬ G.CliqueFree (G.maxDegree + 1) ∨ (G.maxDegree = 2 ∧ G.HasOddCycle)

`Consequences.lean` uses it to state Brooks and Borodin–Kostochka side by side.
