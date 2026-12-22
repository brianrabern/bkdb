import LowComponents

/-! # Colouring a collection of degree-two low components -/

namespace BK9.V3.Static
open Finset SimpleGraph Requests GallaiForest
variable {V L : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A D C S : Finset V} {x y : V}

/-- Three exterior colours on each component suffice to finish every
two-regular set of lows. The prescribed exterior colouring may be arbitrary. -/
theorem extend_cycles (low : D ⊆ lowPart G 4 S) (reg : ∀ v ∈ D, degIn G D v = 2)
    {c : V → ℕ} (col : FourOn G (S \ D) c)
    (many : ∀ C, Component G D C → 3 ≤ ((touching G (S \ D) C).image c).card) :
    ColOn G S 4 := by
  have finish : ListCol G D (residual G S D c) := by
    apply list_components
    intro C p
    have two (v) (hv : v ∈ C) : degIn G C v = 2 := by rw [p.degree hv,reg _ (p.sub hv)]
    have deg (v) (hv : v ∈ C) : degIn G C v ≤ (residual G S D c v).card := by
      rw [p.degree hv]
      exact residual_degree low c v (p.sub hv)
    by_contra no
    obtain ⟨W,w⟩ := lists_equal (two_regular p.conn two) p.nonempty deg no
    obtain ⟨u,hu⟩ := p.nonempty
    have size : W.card = 2 := (w u hu).2.symm.trans (two u hu)
    have ws : W ⊆ range 4 := by
      rw [← (w u hu).1]
      exact sdiff_subset
    have sub : (touching G (S \ D) C).image c ⊆ range 4 \ W := by
      apply image_subset_iff.mpr
      intro v hv
      obtain ⟨vs,a,ha,e⟩ := mem_touching.mp hv
      rw [← (w a ha).1]
      exact mem_sdiff.mpr ⟨mem_range.mpr (col.bound _ vs),fun k =>
        (mem_sdiff.mp k).2 (mem_image_of_mem c (mem_anchors.mpr ⟨vs,e.symm⟩))⟩
    have le := (many C p).trans (card_le_card sub)
    rw [card_sdiff_of_subset ws,size,card_range] at le
    omega
  obtain ⟨d,bc,ok⟩ := glue (fun v hv => mem_range.mpr (col.bound v hv)) col.valid finish
  exact ⟨d,fun v hv => mem_range.mp (bc v hv),ok⟩

/-- The contact requirements for two-regular components consume six or more
incidences each, and can include a specified inequality on exterior positions. -/
theorem colour_cycle_rows [Finite V] [Finite L] [DecidableEq L] (left : V → L)
    (low : D ⊆ lowPart G 4 S) (reg : ∀ v ∈ D, degIn G D v = 2)
    (cap : ∀ v ∈ S \ D, degIn G D v ≤ 2)
    (four : ∀ l, edgeDegree (S \ D) left l ≤ 4)
    (hx : x ∈ S \ D) (hy : y ∈ S \ D) (ne : x ≠ y)
    (edges : ∀ u ∈ S \ D, ∀ v ∈ S \ D, G.Adj u v →
      left u = left v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x)) :
    ColOn G S 4 := by
  classical
  let R := {C // Component G D C}
  let rows (r : R) := r.val
  have sub (r : R) : rows r ⊆ D := r.property.sub
  have dis : Pairwise fun i j => Disjoint (rows i) (rows j) := by
    intro i j ne
    exact Finset.disjoint_left.mpr (fun _ hi hj =>
      ne (Subtype.ext (i.property.unique j.property hi hj)))
  have supply (r : R) : 6 ≤ crossing G (S \ D) (rows r) := by
    have two (v) (hv : v ∈ rows r) : degIn G (S \ D) v = 2 := by
      have h := degIn_union (G := G) (disjoint_sdiff (s := D) (t := S)) v
      rw [union_sdiff_of_subset (low.trans (filter_subset ..)),
        (mem_filter.mp (low (sub r hv))).2,reg _ (sub r hv)] at h
      omega
    rw [crossing,sum_const_nat two]
    obtain ⟨a,ha⟩ := r.property.nonempty
    have : 2 < (rows r).card := by
      have h := degIn_card (G := G) ha
      rw [r.property.degree ha,reg a (r.property.sub ha)] at h
      exact h
    omega
  obtain ⟨c,bc,ok,diff,many⟩ := colour_triples left four sub dis cap supply hx hy ne
  apply extend_cycles low reg (c := c)
  · refine ⟨bc,?_⟩
    intro u hu v hv e
    rcases edges _ hu _ hv e with k | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ok u hu v hv k e.ne
    · exact diff
    · exact diff.symm
  · exact fun C h => many ⟨C,h⟩

end BK9.V3.Static
