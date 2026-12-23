import BK9Proof

/-!
# Borodin–Kostochka at maximum degree nine

`BK9.borodin_kostochka_nine` proves the original `BK9.Statement`.
This module also exposes the theorem using neighbourhood cardinalities
and gives the chromatic-number form used in the claims ledger.
-/

namespace BK9

/-- Every finite simple graph of maximum degree at most nine with no nine-clique
has a proper eight-colouring. The vertex type needs no chosen enumeration. -/
theorem borodin_kostochka_nine_finite {V : Type*} [Finite V] (G : SimpleGraph V)
    (hd : ∀ v, (G.neighborSet v).ncard ≤ 9) (hk : G.CliqueFree 9) : G.Colorable 8 := by
  classical
  let := Fintype.ofFinite V
  let e := (Finite.equivFin V).symm
  let H := G.comap e
  let iso := SimpleGraph.Iso.comap e G
  have dh : ∀ v, H.degree v ≤ 9 := by
    intro v
    have h := hd (iso v)
    rwa [SimpleGraph.ncard_neighborSet, iso.degree_eq] at h
  have fh : H.CliqueFree 9 := hk.comap iso.isContained
  exact (borodin_kostochka_nine _ H dh fh).of_hom iso.symm.toHom

/-- In particular, the chromatic-number formulation of BK9 in the claims ledger
holds even if the maximum degree is only assumed to be at most nine. -/
theorem nine_clique_of_chromaticNumber {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hd : G.maxDegree ≤ 9) (hχ : 9 ≤ G.chromaticNumber) :
    ∃ s, G.IsNClique 9 s := by
  by_contra h
  have free : G.CliqueFree 9 := fun s hs => h ⟨s, hs⟩
  have deg : ∀ v, (G.neighborSet v).ncard ≤ 9 := by
    intro v
    rw [SimpleGraph.ncard_neighborSet]
    exact (G.degree_le_maxDegree v).trans hd
  have bound := (borodin_kostochka_nine_finite G deg free).chromaticNumber_le
  have bad := hχ.trans bound
  norm_num at bad

end BK9
