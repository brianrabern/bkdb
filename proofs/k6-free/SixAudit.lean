import Six

open BK9
open BK9.Six

example {V : Type*} [DecidableEq V] [Fintype V] (G : _root_.SimpleGraph V)
    [DecidableRel (_root_.SimpleGraph.Adj G)]
    (d : ∀ v, _root_.SimpleGraph.degree G v ≤ 6) (free : _root_.SimpleGraph.CliqueFree G 3)
    (bad : ¬ _root_.SimpleGraph.Colorable G 5) :
    ∃ J R, Best G J R ∧ ColOn G R 2 ∧ ¬ ColOn G J 3 ∧
      (∀ x ∈ J, degIn G J x ≤ 4) ∧
      ∀ x, High G J x → 2 * degIn G (highs G J) x ≤
        (J.filter fun z => ¬ G.Adj z x ∧ degIn G J z = 3 ∧ degIn G R z = 3).card :=
  reduction d free bad

#print axioms BK9.Six.exchange_data
#print axioms BK9.Six.expansion
#print axioms BK9.Six.exclusive
#print axioms BK9.Six.reduction
