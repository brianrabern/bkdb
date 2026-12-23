import BK9.GallaiForest

/-!
# Colouring lemmas used by the K₆-free chain (v3 note A-021)

Elementary facts about `ColOn` and `degIn`:

* `colOn_union_add`, `colOn_split`: a set is `(a + r)`-colourable iff it splits into an
  `a`-colourable and an `r`-colourable part.
* `colOn_union_of_no_edges`: gluing two colourings with no edge between the parts.
* `colOn_of_degIn_lt`: a vertex with fewer than `k` neighbours can be added.
* `colOn_erase_of_adj`: **trading the hole**.  If `J` is not `k`-colourable, `J - v` is, and `v` has
  at most `k` neighbours in `J`, then `J - u` is `k`-colourable for every neighbour `u` of `v`.
* `e2`, `e2_insert`, `e2_erase`: twice the number of edges inside a set.
-/

open Finset

namespace BK9.K6Free

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Splitting and joining palettes -/


/-! ### Adding and trading one vertex -/


/-! ### Degrees and edge counts under insertion and deletion -/


theorem degIn_insert_of_notMem {S : Finset V} {v x : V} (hv : v ∉ S) :
    degIn G (insert v S) x = degIn G S x + if G.Adj x v then 1 else 0 := by
  unfold degIn anchors
  rw [filter_insert]
  by_cases h : G.Adj x v
  · simp only [h, ite_true]
    rw [card_insert_of_notMem (fun h' => hv (mem_filter.mp h').1)]
  · simp only [h, ite_false, add_zero]

/-- Twice the number of edges of `G[S]`. -/
def e2 (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ := ∑ x ∈ S, degIn G S x


end BK9.K6Free
