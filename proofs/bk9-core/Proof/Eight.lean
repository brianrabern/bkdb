import Reverse.Minimum
open Finset
namespace BK9.F
open MuleLemmas MuleLists Reverse
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem outer {K : Finset V} {n : ℕ} (h : G.IsNClique n K) {x : V} (hx : x ∈ K) :
    degIn G (univ \ K) x + n = G.degree x + 1 := by
  have ha := degIn_union (G := G) (sdiff_disjoint (s := K) (t := univ)) x
  rw [sdiff_union_of_subset (subset_univ K), degIn_univ] at ha
  have hc : CliqueOn G K := fun _ hu _ hv hne => h.isClique hu hv hne
  have hb := hc.degIn_add_one hx
  rw [h.card_eq] at hb
  omega


end BK9.F
