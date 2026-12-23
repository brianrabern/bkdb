import Six.Fork

/-! # A local example for the disjoint retained pairs -/
open Finset
namespace BK9.Six.Example19

def neighbours : ℕ → List ℕ
  | 0 => [1, 2, 3]
  | 1 => [0, 4, 5]
  | 2 => [0, 6, 7]
  | 3 => [0, 10, 14, 17]
  | 4 => [1, 8, 12, 15]
  | 5 => [1, 11, 17, 18]
  | 6 => [2, 10, 15, 17]
  | 7 => [2, 12, 16, 18]
  | 8 => [4, 10, 13, 16]
  | 9 => [10, 12, 13, 15]
  | 10 => [3, 6, 8, 9]
  | 11 => [5, 12, 14, 16]
  | 12 => [4, 7, 9, 11]
  | 13 => [8, 9, 14, 17]
  | 14 => [3, 11, 13, 18]
  | 15 => [4, 6, 9, 16]
  | 16 => [7, 8, 11, 15]
  | 17 => [3, 5, 6, 13]
  | 18 => [5, 7, 14]
  | _ => []

def edge (x y : Fin 19) : Prop := y.val ∈ neighbours x.val

instance : DecidableRel edge := fun x y => by unfold edge; infer_instance

def graph : SimpleGraph (Fin 19) where
  Adj := edge
  symm := by
    have h : ∀ i j, edge i j → edge j i := by decide +kernel
    exact ⟨h⟩
  loopless := ⟨by change ∀ i, ¬ edge i i; decide +kernel⟩

instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel edge)

set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

theorem free : graph.CliqueFree 3 := by
  have no : ∀ i j k, edge i j → edge j k → ¬ edge k i := by decide +kernel
  intro s hs
  obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := card_eq_three.mp hs.2
  exact no i j k (hs.1 (by simp) (by simp) ij) (hs.1 (by simp) (by simp) jk)
    (hs.1 (by simp) (by simp) ik.symm)

theorem four : ∀ i ∈ univ, degIn graph univ i ≤ 4 := by decide +kernel

/-- Row i gives a colouring after deleting i. Its diagonal entry is unused. -/
def paint : ℕ → List ℕ
  | 0 => [0, 1, 2, 0, 0, 2, 0, 1, 1, 0, 2, 0, 2, 2, 1, 1, 2, 1, 0]
  | 1 => [1, 0, 2, 0, 0, 2, 0, 1, 1, 0, 2, 0, 2, 2, 1, 1, 2, 1, 0]
  | 2 => [2, 1, 0, 0, 0, 2, 0, 1, 1, 0, 2, 0, 2, 2, 1, 1, 2, 1, 0]
  | 3 => [2, 1, 0, 0, 0, 2, 2, 1, 2, 0, 1, 1, 2, 1, 2, 1, 0, 0, 0]
  | 4 => [2, 0, 1, 1, 0, 2, 2, 2, 2, 2, 0, 1, 0, 1, 2, 1, 0, 0, 0]
  | 5 => [0, 1, 1, 2, 0, 0, 2, 2, 2, 2, 0, 2, 1, 0, 1, 1, 0, 1, 0]
  | 6 => [1, 0, 0, 0, 2, 1, 0, 2, 0, 2, 1, 0, 1, 1, 2, 0, 1, 2, 0]
  | 7 => [1, 0, 0, 2, 2, 1, 2, 0, 0, 0, 1, 0, 1, 2, 1, 1, 2, 0, 0]
  | 8 => [1, 2, 0, 2, 0, 1, 2, 2, 0, 0, 1, 2, 1, 2, 1, 1, 0, 0, 0]
  | 9 => [1, 0, 0, 2, 2, 1, 2, 1, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0, 0]
  | 10 => [1, 2, 0, 2, 0, 1, 2, 2, 1, 0, 0, 2, 1, 2, 1, 1, 0, 0, 0]
  | 11 => [2, 1, 1, 1, 0, 2, 2, 2, 2, 2, 0, 0, 1, 1, 2, 1, 0, 0, 0]
  | 12 => [2, 1, 1, 1, 0, 2, 2, 2, 2, 2, 0, 1, 0, 1, 2, 1, 0, 0, 0]
  | 13 => [1, 0, 0, 2, 2, 1, 2, 1, 1, 2, 0, 2, 0, 0, 1, 1, 0, 0, 0]
  | 14 => [0, 2, 1, 1, 0, 1, 2, 2, 2, 2, 0, 2, 1, 1, 0, 1, 0, 0, 0]
  | 15 => [1, 0, 0, 2, 2, 1, 1, 1, 1, 1, 0, 2, 0, 2, 1, 0, 0, 0, 0]
  | 16 => [1, 0, 0, 2, 2, 1, 1, 1, 1, 1, 0, 2, 0, 2, 1, 0, 0, 0, 0]
  | 17 => [1, 0, 0, 2, 2, 1, 2, 1, 1, 2, 0, 2, 0, 0, 1, 1, 0, 0, 0]
  | 18 => [0, 2, 1, 1, 0, 1, 2, 2, 2, 2, 0, 2, 1, 1, 0, 1, 0, 0, 0]
  | _ => []

def colour (i j : Fin 19) : ℕ := (paint i.val)[j.val]?.getD 0

theorem deletion (i : Fin 19) : ColOn graph (univ.erase i) 3 := by
  have h : ∀ i j, colour i j < 3 := by decide +kernel
  have e : ∀ i j k, edge j k → j ≠ i → k ≠ i → colour i j ≠ colour i k := by decide +kernel
  exact ⟨colour i,fun j _ => h i j,fun j a k b g =>
    e i j k g (mem_erase.mp a).1 (mem_erase.mp b).1⟩

/-- A three-colouring would use the two colours at the edge 8–16
and at most one more. Branch on the most constrained vertex and
close each failed branch by a specific monochromatic edge. -/
theorem critical : Crit graph 3 univ := by
  refine ⟨?_,fun i _ => deletion i⟩
  rintro ⟨c,h,e⟩
  have bound (i : Fin 19) : c i < 3 := h i (mem_univ _)
  have clash (i j : Fin 19) (a : edge i j) : c i ≠ c j :=
    e i (mem_univ _) j (mem_univ _) a
  have palette (i : Fin 19) : c i = c 8 ∨ c i = c 16 ∨ c i = 3 - c 8 - c 16 := by
    have := bound i
    have := bound 8
    have := bound 16
    have := clash 8 16 (by decide)
    omega
  have h8 : c 8 = c 8 := rfl
  have h16 : c 16 = c 16 := rfl
  rcases palette 4 with h4|h4|h4
  · exact clash 4 8 (by decide) (h4.trans h8.symm)
  · rcases palette 7 with h7|h7|h7
    · rcases palette 12 with h12|h12|h12
      · exact clash 12 7 (by decide) (h12.trans h7.symm)
      · exact clash 12 4 (by decide) (h12.trans h4.symm)
      · rcases palette 11 with h11|h11|h11
        · rcases palette 5 with h5|h5|h5
          · exact clash 5 11 (by decide) (h5.trans h11.symm)
          · rcases palette 18 with h18|h18|h18
            · exact clash 18 7 (by decide) (h18.trans h7.symm)
            · exact clash 18 5 (by decide) (h18.trans h5.symm)
            · rcases palette 14 with h14|h14|h14
              · exact clash 14 11 (by decide) (h14.trans h11.symm)
              · rcases palette 13 with h13|h13|h13
                · exact clash 13 8 (by decide) (h13.trans h8.symm)
                · exact clash 13 14 (by decide) (h13.trans h14.symm)
                · rcases palette 17 with h17|h17|h17
                  · rcases palette 3 with h3|h3|h3
                    · exact clash 3 17 (by decide) (h3.trans h17.symm)
                    · exact clash 3 14 (by decide) (h3.trans h14.symm)
                    · rcases palette 10 with h10|h10|h10
                      · exact clash 10 8 (by decide) (h10.trans h8.symm)
                      · rcases palette 6 with h6|h6|h6
                        · exact clash 6 17 (by decide) (h6.trans h17.symm)
                        · exact clash 6 10 (by decide) (h6.trans h10.symm)
                        · rcases palette 2 with h2|h2|h2
                          · exact clash 2 7 (by decide) (h2.trans h7.symm)
                          · rcases palette 0 with h0|h0|h0
                            · rcases palette 9 with h9|h9|h9
                              · rcases palette 15 with h15|h15|h15
                                · exact clash 15 9 (by decide) (h15.trans h9.symm)
                                · exact clash 15 16 (by decide) (h15.trans h16.symm)
                                · exact clash 15 6 (by decide) (h15.trans h6.symm)
                              · exact clash 9 10 (by decide) (h9.trans h10.symm)
                              · exact clash 9 13 (by decide) (h9.trans h13.symm)
                            · exact clash 0 2 (by decide) (h0.trans h2.symm)
                            · exact clash 0 3 (by decide) (h0.trans h3.symm)
                          · exact clash 2 6 (by decide) (h2.trans h6.symm)
                      · exact clash 10 3 (by decide) (h10.trans h3.symm)
                  · exact clash 17 5 (by decide) (h17.trans h5.symm)
                  · exact clash 17 13 (by decide) (h17.trans h13.symm)
              · exact clash 14 18 (by decide) (h14.trans h18.symm)
          · rcases palette 1 with h1|h1|h1
            · rcases palette 18 with h18|h18|h18
              · exact clash 18 7 (by decide) (h18.trans h7.symm)
              · rcases palette 14 with h14|h14|h14
                · exact clash 14 11 (by decide) (h14.trans h11.symm)
                · exact clash 14 18 (by decide) (h14.trans h18.symm)
                · rcases palette 13 with h13|h13|h13
                  · exact clash 13 8 (by decide) (h13.trans h8.symm)
                  · rcases palette 9 with h9|h9|h9
                    · rcases palette 17 with h17|h17|h17
                      · rcases palette 3 with h3|h3|h3
                        · exact clash 3 17 (by decide) (h3.trans h17.symm)
                        · rcases palette 0 with h0|h0|h0
                          · exact clash 0 1 (by decide) (h0.trans h1.symm)
                          · exact clash 0 3 (by decide) (h0.trans h3.symm)
                          · rcases palette 2 with h2|h2|h2
                            · exact clash 2 7 (by decide) (h2.trans h7.symm)
                            · rcases palette 6 with h6|h6|h6
                              · exact clash 6 17 (by decide) (h6.trans h17.symm)
                              · exact clash 6 2 (by decide) (h6.trans h2.symm)
                              · rcases palette 10 with h10|h10|h10
                                · exact clash 10 9 (by decide) (h10.trans h9.symm)
                                · exact clash 10 3 (by decide) (h10.trans h3.symm)
                                · exact clash 10 6 (by decide) (h10.trans h6.symm)
                            · exact clash 2 0 (by decide) (h2.trans h0.symm)
                        · exact clash 3 14 (by decide) (h3.trans h14.symm)
                      · exact clash 17 13 (by decide) (h17.trans h13.symm)
                      · exact clash 17 5 (by decide) (h17.trans h5.symm)
                    · exact clash 9 13 (by decide) (h9.trans h13.symm)
                    · exact clash 9 12 (by decide) (h9.trans h12.symm)
                  · exact clash 13 14 (by decide) (h13.trans h14.symm)
              · exact clash 18 5 (by decide) (h18.trans h5.symm)
            · exact clash 1 4 (by decide) (h1.trans h4.symm)
            · exact clash 1 5 (by decide) (h1.trans h5.symm)
        · exact clash 11 16 (by decide) (h11.trans h16.symm)
        · exact clash 11 12 (by decide) (h11.trans h12.symm)
    · exact clash 7 16 (by decide) (h7.trans h16.symm)
    · rcases palette 12 with h12|h12|h12
      · rcases palette 11 with h11|h11|h11
        · exact clash 11 12 (by decide) (h11.trans h12.symm)
        · exact clash 11 16 (by decide) (h11.trans h16.symm)
        · rcases palette 5 with h5|h5|h5
          · rcases palette 1 with h1|h1|h1
            · exact clash 1 5 (by decide) (h1.trans h5.symm)
            · exact clash 1 4 (by decide) (h1.trans h4.symm)
            · rcases palette 18 with h18|h18|h18
              · exact clash 18 5 (by decide) (h18.trans h5.symm)
              · rcases palette 14 with h14|h14|h14
                · rcases palette 3 with h3|h3|h3
                  · exact clash 3 14 (by decide) (h3.trans h14.symm)
                  · rcases palette 10 with h10|h10|h10
                    · exact clash 10 8 (by decide) (h10.trans h8.symm)
                    · exact clash 10 3 (by decide) (h10.trans h3.symm)
                    · rcases palette 9 with h9|h9|h9
                      · exact clash 9 12 (by decide) (h9.trans h12.symm)
                      · rcases palette 17 with h17|h17|h17
                        · exact clash 17 5 (by decide) (h17.trans h5.symm)
                        · exact clash 17 3 (by decide) (h17.trans h3.symm)
                        · rcases palette 13 with h13|h13|h13
                          · exact clash 13 14 (by decide) (h13.trans h14.symm)
                          · exact clash 13 9 (by decide) (h13.trans h9.symm)
                          · exact clash 13 17 (by decide) (h13.trans h17.symm)
                      · exact clash 9 10 (by decide) (h9.trans h10.symm)
                  · rcases palette 10 with h10|h10|h10
                    · exact clash 10 8 (by decide) (h10.trans h8.symm)
                    · rcases palette 9 with h9|h9|h9
                      · exact clash 9 12 (by decide) (h9.trans h12.symm)
                      · exact clash 9 10 (by decide) (h9.trans h10.symm)
                      · rcases palette 17 with h17|h17|h17
                        · exact clash 17 5 (by decide) (h17.trans h5.symm)
                        · rcases palette 13 with h13|h13|h13
                          · exact clash 13 14 (by decide) (h13.trans h14.symm)
                          · exact clash 13 17 (by decide) (h13.trans h17.symm)
                          · exact clash 13 9 (by decide) (h13.trans h9.symm)
                        · exact clash 17 3 (by decide) (h17.trans h3.symm)
                    · exact clash 10 3 (by decide) (h10.trans h3.symm)
                · exact clash 14 18 (by decide) (h14.trans h18.symm)
                · exact clash 14 11 (by decide) (h14.trans h11.symm)
              · exact clash 18 7 (by decide) (h18.trans h7.symm)
          · rcases palette 18 with h18|h18|h18
            · rcases palette 14 with h14|h14|h14
              · exact clash 14 18 (by decide) (h14.trans h18.symm)
              · rcases palette 13 with h13|h13|h13
                · exact clash 13 8 (by decide) (h13.trans h8.symm)
                · exact clash 13 14 (by decide) (h13.trans h14.symm)
                · rcases palette 9 with h9|h9|h9
                  · exact clash 9 12 (by decide) (h9.trans h12.symm)
                  · rcases palette 10 with h10|h10|h10
                    · exact clash 10 8 (by decide) (h10.trans h8.symm)
                    · exact clash 10 9 (by decide) (h10.trans h9.symm)
                    · rcases palette 3 with h3|h3|h3
                      · rcases palette 17 with h17|h17|h17
                        · exact clash 17 3 (by decide) (h17.trans h3.symm)
                        · exact clash 17 5 (by decide) (h17.trans h5.symm)
                        · exact clash 17 13 (by decide) (h17.trans h13.symm)
                      · exact clash 3 14 (by decide) (h3.trans h14.symm)
                      · exact clash 3 10 (by decide) (h3.trans h10.symm)
                  · exact clash 9 13 (by decide) (h9.trans h13.symm)
              · exact clash 14 11 (by decide) (h14.trans h11.symm)
            · exact clash 18 5 (by decide) (h18.trans h5.symm)
            · exact clash 18 7 (by decide) (h18.trans h7.symm)
          · exact clash 5 11 (by decide) (h5.trans h11.symm)
      · exact clash 12 4 (by decide) (h12.trans h4.symm)
      · exact clash 12 7 (by decide) (h12.trans h7.symm)
  · rcases palette 15 with h15|h15|h15
    · rcases palette 6 with h6|h6|h6
      · exact clash 6 15 (by decide) (h6.trans h15.symm)
      · rcases palette 10 with h10|h10|h10
        · exact clash 10 8 (by decide) (h10.trans h8.symm)
        · exact clash 10 6 (by decide) (h10.trans h6.symm)
        · rcases palette 9 with h9|h9|h9
          · exact clash 9 15 (by decide) (h9.trans h15.symm)
          · rcases palette 12 with h12|h12|h12
            · rcases palette 7 with h7|h7|h7
              · exact clash 7 12 (by decide) (h7.trans h12.symm)
              · exact clash 7 16 (by decide) (h7.trans h16.symm)
              · rcases palette 11 with h11|h11|h11
                · exact clash 11 12 (by decide) (h11.trans h12.symm)
                · exact clash 11 16 (by decide) (h11.trans h16.symm)
                · rcases palette 13 with h13|h13|h13
                  · exact clash 13 8 (by decide) (h13.trans h8.symm)
                  · exact clash 13 9 (by decide) (h13.trans h9.symm)
                  · rcases palette 17 with h17|h17|h17
                    · rcases palette 3 with h3|h3|h3
                      · exact clash 3 17 (by decide) (h3.trans h17.symm)
                      · rcases palette 5 with h5|h5|h5
                        · exact clash 5 17 (by decide) (h5.trans h17.symm)
                        · rcases palette 1 with h1|h1|h1
                          · rcases palette 0 with h0|h0|h0
                            · exact clash 0 1 (by decide) (h0.trans h1.symm)
                            · exact clash 0 3 (by decide) (h0.trans h3.symm)
                            · rcases palette 14 with h14|h14|h14
                              · rcases palette 18 with h18|h18|h18
                                · exact clash 18 14 (by decide) (h18.trans h14.symm)
                                · exact clash 18 5 (by decide) (h18.trans h5.symm)
                                · exact clash 18 7 (by decide) (h18.trans h7.symm)
                              · exact clash 14 3 (by decide) (h14.trans h3.symm)
                              · exact clash 14 13 (by decide) (h14.trans h13.symm)
                          · exact clash 1 5 (by decide) (h1.trans h5.symm)
                          · exact clash 1 4 (by decide) (h1.trans h4.symm)
                        · exact clash 5 11 (by decide) (h5.trans h11.symm)
                      · exact clash 3 10 (by decide) (h3.trans h10.symm)
                    · exact clash 17 6 (by decide) (h17.trans h6.symm)
                    · exact clash 17 13 (by decide) (h17.trans h13.symm)
            · exact clash 12 9 (by decide) (h12.trans h9.symm)
            · exact clash 12 4 (by decide) (h12.trans h4.symm)
          · exact clash 9 10 (by decide) (h9.trans h10.symm)
      · rcases palette 10 with h10|h10|h10
        · exact clash 10 8 (by decide) (h10.trans h8.symm)
        · rcases palette 9 with h9|h9|h9
          · exact clash 9 15 (by decide) (h9.trans h15.symm)
          · exact clash 9 10 (by decide) (h9.trans h10.symm)
          · rcases palette 13 with h13|h13|h13
            · exact clash 13 8 (by decide) (h13.trans h8.symm)
            · rcases palette 17 with h17|h17|h17
              · rcases palette 3 with h3|h3|h3
                · exact clash 3 17 (by decide) (h3.trans h17.symm)
                · exact clash 3 10 (by decide) (h3.trans h10.symm)
                · rcases palette 14 with h14|h14|h14
                  · rcases palette 11 with h11|h11|h11
                    · exact clash 11 14 (by decide) (h11.trans h14.symm)
                    · exact clash 11 16 (by decide) (h11.trans h16.symm)
                    · rcases palette 5 with h5|h5|h5
                      · exact clash 5 17 (by decide) (h5.trans h17.symm)
                      · rcases palette 1 with h1|h1|h1
                        · rcases palette 0 with h0|h0|h0
                          · exact clash 0 1 (by decide) (h0.trans h1.symm)
                          · rcases palette 2 with h2|h2|h2
                            · rcases palette 7 with h7|h7|h7
                              · exact clash 7 2 (by decide) (h7.trans h2.symm)
                              · exact clash 7 16 (by decide) (h7.trans h16.symm)
                              · rcases palette 18 with h18|h18|h18
                                · exact clash 18 14 (by decide) (h18.trans h14.symm)
                                · exact clash 18 5 (by decide) (h18.trans h5.symm)
                                · exact clash 18 7 (by decide) (h18.trans h7.symm)
                            · exact clash 2 0 (by decide) (h2.trans h0.symm)
                            · exact clash 2 6 (by decide) (h2.trans h6.symm)
                          · exact clash 0 3 (by decide) (h0.trans h3.symm)
                        · exact clash 1 5 (by decide) (h1.trans h5.symm)
                        · exact clash 1 4 (by decide) (h1.trans h4.symm)
                      · exact clash 5 11 (by decide) (h5.trans h11.symm)
                  · exact clash 14 13 (by decide) (h14.trans h13.symm)
                  · exact clash 14 3 (by decide) (h14.trans h3.symm)
              · exact clash 17 13 (by decide) (h17.trans h13.symm)
              · exact clash 17 6 (by decide) (h17.trans h6.symm)
            · exact clash 13 9 (by decide) (h13.trans h9.symm)
        · exact clash 10 6 (by decide) (h10.trans h6.symm)
    · exact clash 15 16 (by decide) (h15.trans h16.symm)
    · exact clash 15 4 (by decide) (h15.trans h4.symm)

/-- The entire boundary is independent and every boundary vertex is high. -/
theorem witness :
    graph.CliqueFree 3 ∧ (∀ i ∈ univ, degIn graph univ i ≤ 4) ∧
    Fork graph univ (((univ.erase 0).erase 1).erase 2) 0 1 2 3 {4,5} {6,7} ∧
    ∀ i ∈ ({3,4,5,6,7} : Finset (Fin 19)), degIn graph univ i = 4 ∧
      ∀ j ∈ ({3,4,5,6,7} : Finset (Fin 19)), ¬ graph.Adj i j := by
  refine ⟨free,four,?_,by decide +kernel⟩
  refine ⟨critical,⟨mem_univ _,?_⟩,?_,?_,?_,?_,?_,?_,rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    decide +kernel

end BK9.Six.Example19
