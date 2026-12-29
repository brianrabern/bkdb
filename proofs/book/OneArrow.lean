import RepairFive

/-! # A cluster of triangles with one extra arrow per vertex

Every induced subgraph has average degree at most four. A critical
obstruction would have to be a five-clique in which the original graph
is a union of whole triangles.
-/
namespace ThreeEdges.Arrows
open Finset SimpleGraph BK9 BK9.V3
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : Finset V}

def extra (G : SimpleGraph V) (f : V → V) : SimpleGraph V where
  Adj x y := G.Adj x y ∨ (x ≠ y ∧ (f x = y ∨ f y = x))
  symm := by
    constructor
    rintro x y (a|⟨n,h⟩)
    · exact .inl a.symm
    exact .inr ⟨n.symm,h.symm⟩
  loopless := by constructor; rintro x (g|⟨n,_⟩); exact g.ne rfl; exact n rfl

theorem not_five {r : ℕ} (size : H.card = 5) (low : 2 ≤ r) (high : r ≤ 3)
    (two : ∀ x ∈ H, degIn G H x = r)
    (join : ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x ≠ y → G.Adj x z → G.Adj y z → G.Adj x y) :
    False := by
  obtain ⟨x,a⟩ := card_pos.mp (show 0 < H.card by omega)
  let T := insert x (anchors G H x)
  have sub : T ⊆ H := insert_subset a (filter_subset ..)
  have num : T.card = r+1 := by
    rw [show T = insert x (anchors G H x) from rfl,card_insert_of_notMem
      (fun h => (mem_anchors.mp h).2.ne rfl)]
    exact congrArg Nat.succ (two x a)
  have k := card_sdiff_add_card_eq_card sub
  obtain ⟨y,b⟩ := card_pos.mp (show 0 < (H \ T).card by omega)
  obtain ⟨i,n⟩ := mem_sdiff.mp b
  have sep : Disjoint T (insert y (anchors G H y)) := by
    apply Finset.disjoint_left.mpr
    intro z u v
    have yz : G.Adj y z := (mem_anchors.mp ((mem_insert.mp v).resolve_left
      (by rintro rfl; exact n u))).2
    apply n
    refine mem_insert_of_mem (mem_anchors.mpr ⟨i,?_⟩)
    rcases mem_insert.mp u with rfl|t
    · exact yz.symm
    exact join _ a _ i _ (mem_anchors.mp t).1
      (by rintro rfl; exact n (mem_insert_self ..)) (mem_anchors.mp t).2 yz
  have count := card_le_card (union_subset sub
    (insert_subset i (show anchors G H y ⊆ H from filter_subset ..)))
  rw [card_union_of_disjoint sep,num,card_insert_of_notMem
    (fun h => (mem_anchors.mp h).2.ne rfl)] at count
  have : (anchors G H y).card = r := two y i
  omega

theorem colour [Fintype V] (two : ∀ x ∈ H, degIn G H x ≤ 2)
    (join : ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x ≠ y → G.Adj x z → G.Adj y z → G.Adj x y)
    (f : V → V) : ColOn (extra G f) H 4 := by
  classical
  by_contra no
  obtain ⟨W,sub,F,le,h,_⟩ := exists_criticalOn no
  let incoming := fun x => W.filter fun y => f y = x
  have cost (x) (a : x ∈ W) :
      degIn F W x ≤ degIn G W x + 1 + (incoming x).card := by
    have inc : anchors F W x ⊆ insert (f x) (anchors G W x) ∪ incoming x := by
      intro y b
      obtain ⟨i,e⟩ := mem_anchors.mp b
      rcases le e with g|⟨_,r|r⟩
      · exact mem_union_left _ (mem_insert_of_mem (mem_anchors.mpr ⟨i,g⟩))
      · exact mem_union_left _ (mem_insert.mpr (.inl r.symm))
      exact mem_union_right _ (mem_filter.mpr ⟨i,r⟩)
    exact (card_le_card inc).trans ((card_union_le ..).trans
      (Nat.add_le_add_right (card_insert_le ..) _))
  have total : ∑ x ∈ W, (incoming x).card ≤ W.card := by
    unfold incoming
    simp only [card_filter]
    rw [sum_comm]
    calc
      _ ≤ ∑ _y ∈ W, 1 := sum_le_sum (fun y _ => by
        rw [sum_ite_eq]; split <;> omega)
      _ = _ := by simp
  have lo (x) (a : x ∈ W) : 4 ≤ degIn F W x := h.min_degree a
  have hi (x) (a : x ∈ W) : degIn G W x ≤ 2 := (degIn_mono sub x).trans (two x (sub a))
  have l := sum_le_sum lo
  have u := sum_le_sum hi
  have t := sum_le_sum cost
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul] at t
  rw [sum_const,smul_eq_mul] at l u
  have reg := (sum_eq_sum_iff_of_le lo).mp (by rw [sum_const,smul_eq_mul]; omega)
  have old := (sum_eq_sum_iff_of_le hi).mp (by rw [sum_const,smul_eq_mul]; omega)
  have cl := h.crit.clique_of_degIn_le (by decide) (fun x a => (reg x a).ge)
  exact not_five cl.card_eq le_rfl (by decide : 2 ≤ 3) old (fun x a y b z c => join x (sub a) y (sub b) z (sub c))

end ThreeEdges.Arrows
