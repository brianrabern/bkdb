import Partition.HighAlternatives

/-! # A353 v2 VI §4. Missing-edge eights as entire large classes -/

namespace BK9.V3.Partition
open Finset BK9.F.Parts

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {x y a b : V} {F K X Q : Finset V}

structure Broken (G : SimpleGraph V) (F : Finset V) (a b : V) : Prop
    extends Tips.Display G F a b where
  six : F.card = 6

omit [DecidableEq V] [Fintype V] [DecidableRel G.Adj] in
theorem Broken.symm (d : Broken G F a b) : Broken G F b a :=
  ⟨display_symm d.toDisplay,d.six⟩

omit [DecidableEq V] [Fintype V] [DecidableRel G.Adj] in
theorem Broken.core (d : Broken G F a b) : G.IsNClique 6 F :=
  ⟨fun _ i _ j => d.clique _ i _ j,d.six⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem Broken.tip (d : Broken G F a b) : Large G a :=
  ⟨_,d.core.insert d.left,mem_insert_self _ _⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem Broken.large (d : Broken G F a b) (xf : x ∈ F) : Large G x :=
  ⟨_,d.core.insert d.left,mem_insert_of_mem xf⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem Broken.key (d : Broken G F a b) (xf : x ∈ F) : Key G (F ∪ {a,b}) x := by
  intro v hv ne
  rcases mem_union.mp hv with vf | pair
  · exact d.clique _ vf _ xf ne
  rcases mem_insert.mp pair with rfl | eq
  · exact d.left _ xf
  rw [mem_singleton.mp eq]
  exact d.right _ xf

/-- A seven meeting any six-class belongs to that class. -/
theorem seven_inside (m : Reverse.Minimum G) (piece : Piece G X)
    (seven : G.IsNClique 7 K) (xk : x ∈ K) (xx : x ∈ X) : K ⊆ X := by
  intro y yk
  have small : ({x,y} : Finset V).card ≤ 6 := by
    have := card_insert_le x ({y} : Finset V)
    rw [card_singleton] at this
    omega
  obtain ⟨A,pair,sub,size⟩ := exists_subsuperset_card_eq
    (insert_subset xk (singleton_subset_iff.mpr yk)) small (by rw [seven.card_eq]; decide)
  have six : G.IsNClique 6 A := ⟨fun _ i _ j => seven.isClique (sub i) (sub j),size⟩
  have eq := piece.six_eq m six (not_disjoint_iff.mpr ⟨x,pair (by simp),xx⟩)
  rw [← eq]
  exact BK9.F.Parts.self six (pair (by simp))

theorem large_five_inside (m : Reverse.Minimum G) (piece : Piece G X)
    (large : Large G x) (five : G.IsNClique 5 Q) (xq : x ∈ Q) (xx : x ∈ X) :
    Q ⊆ X := by
  obtain ⟨K,seven,hit⟩ := large
  obtain ⟨L,cl,sub⟩ := Tips.five_in_seven m seven five (not_disjoint_iff.mpr ⟨x,hit,xq⟩)
  exact sub.trans (seven_inside m piece cl (sub xq) xx)

theorem Broken.piece (d : Broken G F a b) (m : Reverse.Minimum G) :
    Piece G (F ∪ {a,b}) := by
  have cl : Piece G (part G F) := ⟨F,d.core,rfl⟩
  have inc := BK9.F.Parts.self d.core
  obtain ⟨u,uf⟩ := card_pos.mp (show 0 < F.card by rw [d.six]; decide)
  have am := seven_inside m cl (d.core.insert d.left) (mem_insert_of_mem uf) (inc uf)
  have bm := seven_inside m cl (d.core.insert d.right) (mem_insert_of_mem uf) (inc uf)
  have sub : F ∪ {a,b} ⊆ part G F := union_subset inc (insert_subset
    (am (mem_insert_self _ _)) (singleton_subset_iff.mpr (bm (mem_insert_self _ _))))
  exact ⟨F,d.core,eq_of_subset_of_card_le sub (by
    rw [card_union_of_disjoint d.toDisplay.disjoint,d.six,card_pair d.ne]
    exact cl.size m)⟩

theorem Broken.nonedge_in (d : Broken G F a b) (m : Reverse.Minimum G)
    (e : Broken G K x y) (mem : x ∈ F ∪ {a,b}) : x ∈ ({a,b} : Finset V) ∧ y ∈ ({a,b} : Finset V) := by
  have eq := (d.piece m).same (e.piece m) m
    (not_disjoint_iff.mpr ⟨x,mem,by simp⟩)
  have hit : y ∈ F ∪ {a,b} := by rw [eq]; simp
  exact ⟨(mem_union.mp mem).resolve_left (fun h => e.nonedge (d.key h _ hit e.ne.symm).symm),
    (mem_union.mp hit).resolve_left (fun h => e.nonedge (d.key h _ mem e.ne))⟩

theorem Broken.universal (d : Broken G F a b) (m : Reverse.Minimum G) (xf : x ∈ F) :
    ¬ MissingTip G x := by
  rintro ⟨K,y,size,e⟩
  exact disjoint_left.mp d.toDisplay.disjoint xf
    (d.nonedge_in m (show Broken G K x y from ⟨e,size⟩) (mem_union_left _ xf)).1

end BK9.V3.Partition
