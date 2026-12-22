import TriangleReduction

/-! # Four-cliques meeting a terminal triangle or one of its tips -/

namespace BK9.V3.LowTriangle
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S T Q : Finset V} {x y : V}
variable (d : LowTriangle G S T x y)
include d

omit [DecidableEq V] in
theorem swap : LowTriangle G S T y x :=
  ⟨d.size,d.low,d.clique,d.hy,d.hx,d.ne.symm,fun e => d.missing e.symm,d.second,d.first⟩

theorem four_meets (sub : Q ⊆ S) (size : Q.card = 4) (cl : CliqueOn G Q)
    {u : V} (hu : u ∈ T) (uq : u ∈ Q) : Q = insert x T ∨ Q = insert y T := by
  have inc : Q ⊆ insert x (insert y T) := by
    intro v hv
    by_cases same : u = v
    · exact mem_insert_of_mem (mem_insert_of_mem (same ▸ hu))
    have mem : v ∈ anchors G S u := mem_anchors.mpr ⟨sub hv,cl _ uq _ hv same⟩
    rw [d.neighbors hu] at mem
    exact (mem_erase.mp mem).2
  by_cases a : x ∈ Q
  · have out : y ∉ Q := fun hy => d.missing (cl _ a _ hy d.ne)
    left
    apply eq_of_subset_of_card_le
    · intro v hv
      rcases mem_insert.mp (inc hv) with h | h
      · exact mem_insert.mpr (.inl h)
      · exact mem_insert_of_mem ((mem_insert.mp h).resolve_left fun eq => out (eq ▸ hv))
    · rw [size,card_insert_of_notMem d.x_out,d.size]
  · right
    apply eq_of_subset_of_card_le
    · exact fun _ hv => (mem_insert.mp (inc hv)).resolve_left fun eq => a (eq ▸ hv)
    · rw [size,card_insert_of_notMem d.y_out,d.size]

theorem four_tip (sub : Q ⊆ S) (size : Q.card = 4) (cl : CliqueOn G Q)
    (hx : x ∈ Q) (cap : degIn G S x ≤ 5) : Q = insert x T := by
  have meet : (Q ∩ T).Nonempty := by
    by_contra no
    have dis := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp no)
    have inc : Q.erase x ∪ T ⊆ anchors G S x := by
      intro v hv
      rcases mem_union.mp hv with h | h
      · obtain ⟨n,m⟩ := mem_erase.mp h
        exact mem_anchors.mpr ⟨sub m, cl _ hx _ m n.symm⟩
      · exact mem_anchors.mpr ⟨(mem_filter.mp (d.low h)).1,d.first _ h⟩
    have bound := (card_le_card inc).trans cap
    rw [card_union_of_disjoint (dis.mono_left (erase_subset ..)), card_erase_of_mem hx,
      size,d.size] at bound
    omega
  obtain ⟨u,hu⟩ := meet
  obtain ⟨uq,ut⟩ := mem_inter.mp hu
  exact (d.four_meets sub size cl ut uq).resolve_right fun eq => d.x_not (eq ▸ hx)

theorem four_disjoint (sub : Q ⊆ S) (size : Q.card = 4) (cl : CliqueOn G Q)
    (cx : degIn G S x ≤ 5) (cy : degIn G S y ≤ 5)
    {v : V} (hv : v ∈ Q) (out : v ∈ rest S T x y) :
    Q ⊆ rest S T x y := by
  have missing : v ∉ insert x (insert y T) := (mem_sdiff.mp out).2
  have a : Q ≠ insert x T := by
    intro eq
    apply missing
    exact insert_subset_insert x (subset_insert y T) (eq ▸ hv)
  have b : Q ≠ insert y T := fun eq => missing (mem_insert_of_mem (eq ▸ hv))
  intro u hu
  refine mem_sdiff.mpr ⟨sub hu,?_⟩
  simp only [mem_insert]
  rintro (rfl | rfl | ut)
  · exact a (d.four_tip sub size cl hu cx)
  · exact b (d.swap.four_tip sub size cl hu cy)
  · exact (d.four_meets sub size cl ut hu).elim a b

end BK9.V3.LowTriangle
