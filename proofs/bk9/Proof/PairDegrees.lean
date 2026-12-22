import CriticalSplit

/-! # Components and degrees at the two sides of a separating pair -/

namespace BK9.V3
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G F K : SimpleGraph V} {S L R A : Finset V} {x y : V}

/-- Deletion of adjacent vertices cannot disconnect any critical graph. -/
theorem CriticalOn.delete_adjacent (h : CriticalOn G S) (hx : x ∈ S) (hy : y ∈ S)
    (e : G.Adj x y) : ConnOn G ((S.erase x).erase y) := by
  by_contra sep
  obtain ⟨_,_,p⟩ := h.ordered_shores hx hy e.ne sep
  exact p.missing h e

omit [DecidableEq V] in
theorem transport_conn {D : Finset V} (h : ConnOn F D)
    (adj : ∀ u ∈ D, ∀ v ∈ D, F.Adj u v → G.Adj u v) : ConnOn G D := by
  intro u hu v hv
  have path := h u hu v hv
  clear hv
  induction path with
  | refl => exact .refl
  | tail h e ih => exact ih.tail ⟨adj _ (GallaiForest.Reach.mem h hu) _ e.2 e.1, e.2⟩

theorem OrderedShores.connected (p : OrderedShores G S L R x y) (h : CriticalOn G S) :
    ConnOn G L ∧ ConnOn G R := by
  constructor
  · have edge : (G ⊔ edge x y).Adj x y := (p.restored_adj ..).mpr (.inr (.inl ⟨rfl,rfl⟩))
    have hc := (p.edge_critical h).delete_adjacent (mem_insert_self ..)
      (mem_insert_of_mem (mem_insert_self ..)) edge
    rw [erase_insert (by simp [p.ne, p.swap.x_not]), erase_insert p.swap.y_not] at hc
    apply transport_conn hc
    intro u hu v _ e
    exact ((p.restored_adj ..).mp e).resolve_right (by
      rintro (⟨rfl,_⟩ | ⟨rfl,_⟩)
      · exact p.swap.x_not hu
      · exact p.swap.y_not hu)
  · have hc := (p.split_critical h).two_connected.2 x (mem_insert_self ..)
    rw [erase_insert p.x_not] at hc
    exact transport_conn hc fun _ hu _ hv => (foldGraph.interior p.rsub p.x_not hu hv).mp

namespace OreJoin
variable (j : OreJoin G S F A K R x y)
variable [DecidableRel G.Adj] [DecidableRel F.Adj] [DecidableRel K.Adj]
include j

/-- Exactly three contacts on the edge shore and two on the split shore.
Only the two separator vertices need a degree bound. -/
theorem critical_degrees (a : CriticalOn F A) (b : CriticalOn K (insert x R))
    (cx : degIn G S x ≤ 5) (cy : degIn G S y ≤ 5) :
    degIn G S x = 5 ∧ degIn G S y = 5 ∧ degIn G A x = 3 ∧ degIn G A y = 3 ∧
    degIn G R x = 2 ∧ degIn G R y = 2 ∧ degIn F A x = 4 ∧ degIn F A y = 4 ∧
    degIn K (insert x R) x = 4 := by
  have := a.min_degree j.hx
  have := a.min_degree j.hy
  have := b.min_degree (mem_insert_self ..)
  have := j.deg_x
  have := j.deg_y
  have := j.deg_split
  have sumx : degIn G S x = degIn G A x + degIn G R x := by
    rw [j.support, degIn_union j.disjoint]
  have sumy : degIn G S y = degIn G A y + degIn G R y := by
    rw [j.support, degIn_union j.disjoint]
  omega

theorem critical_caps (a : CriticalOn F A) (b : CriticalOn K (insert x R))
    (cap : ∀ v ∈ S, degIn G S v ≤ 5) :
    (∀ v ∈ A, degIn F A v ≤ 5) ∧ (∀ v ∈ insert x R, degIn K (insert x R) v ≤ 5) := by
  have left : A ⊆ S := j.support.symm ▸ subset_union_left
  have right : R ⊆ S := j.support.symm ▸ subset_union_right
  obtain ⟨_,_,_,_,_,_,dx,dy,dz⟩ :=
    j.critical_degrees a b (cap x (left j.hx)) (cap y (left j.hy))
  constructor
  · intro v hv
    by_cases vx : v = x
    · rw [vx,dx]; decide
    by_cases vy : v = y
    · rw [vy,dy]; decide
    rw [← j.deg_edge_interior hv vx vy]
    exact cap v (left hv)
  · intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · rw [dz]; decide
    rw [← j.deg_split_interior hv]
    exact cap v (right hv)

end OreJoin

theorem CriticalOn.separator_high [DecidableRel G.Adj] (h : CriticalOn G S)
    (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) (sep : ¬ ConnOn G ((S.erase x).erase y))
    (cx : degIn G S x ≤ 5) (cy : degIn G S y ≤ 5) :
    ¬ G.Adj x y ∧ degIn G S x = 5 ∧ degIn G S y = 5 := by
  classical
  obtain ⟨F,A,K,R,j,a,b,_,_⟩ := h.ore_split hx hy ne sep
  obtain ⟨dx,dy,_⟩ := j.critical_degrees a b cx cy
  exact ⟨j.missing, dx,dy⟩

end BK9.V3
