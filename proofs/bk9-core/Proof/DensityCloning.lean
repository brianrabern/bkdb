import CloneGraph

/-! # Low vertices of four-cliques and coverage of adjacent lows -/

namespace BK9.V3.DensityMinimum
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Finite V] {G H : SimpleGraph V}
variable [DecidableRel G.Adj] [DecidableRel H.Adj] {S W R Q : Finset V}
variable {x y : V}

/-- The first structural hypothesis for discharging. -/
theorem unique (m : DensityMinimum G S) :
    ∀ Q ⊆ S, Q.card = 4 → CliqueOn G Q → (Q.filter fun v => degIn G S v = 4).card ≤ 1 := by
  intro Q qs four cl
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨xq,lx⟩ := mem_filter.mp hx
  obtain ⟨yq,ly⟩ := mem_filter.mp hy
  by_contra ne
  apply m.no_twins (x := x) (y := y)
  refine ⟨qs xq,qs yq,cl x xq y yq ne,lx,ly,?_⟩
  have contact := m.same_contact qs cl four xq yq lx ly
  ext v
  by_cases vq : v ∈ Q
  · by_cases k : v ∈ S \ {x,y}
    · obtain ⟨_,no⟩ := mem_sdiff.mp k
      have xv : G.Adj x v := cl x xq v vq (by rintro rfl; exact no (by simp))
      have yv : G.Adj y v := cl y yq v vq (by rintro rfl; exact no (by simp))
      simp [mem_anchors,k,xv,yv]
    · simp [mem_anchors,k]
  · have e : v ∈ S \ {x,y} ↔ v ∈ S \ Q := by
      have k : v ∉ ({x,y} : Finset V) :=
        fun h => vq (insert_subset xq (singleton_subset_iff.mpr yq) h)
      simp [vq,k]
    simp only [mem_anchors,e]
    exact mem_anchors.symm.trans ((show v ∈ anchors G (S \ Q) x ↔ v ∈ anchors G (S \ Q) y
      by rw [contact]).trans mem_anchors)

/-- Any critical graph with twins, of no greater order or degree sum than a
minimum counterexample, satisfies the density alternative. In the tie case a
new failure would itself be a minimum counterexample with twins. -/
theorem twins_bound (m : DensityMinimum G S) (cr : CriticalOn H W)
    (t : LowTwins H W x y) (size : W.card ≤ S.card)
    (tie : W.card = S.card → potential G S ≤ potential H W) : DensityBound H W := by
  rcases size.lt_or_eq with lt | eq
  · exact m.smaller_order lt cr
  have deg : degreeSum H W ≤ degreeSum G S := by
    have z := tie eq
    rw [potential_degreeSum,potential_degreeSum] at z
    omega
  rcases deg.lt_or_eq with lt | same
  · exact m.smaller H W (.inr ⟨eq,lt⟩) cr
  by_contra no
  have bad : DensityFailure H W :=
    ⟨cr,fun h => no (.inl h),by have := m.large; have := tie eq; omega⟩
  have n : DensityMinimum H W :=
    ⟨bad,fun F _ A small => m.smaller F A (by rwa [← eq,← same])⟩
  exact n.no_twins t

/-- Deleting the clone from an Ore critical witness leaves a low four-clique,
and at most two of its vertices can gain exterior neighbours. -/
theorem no_ore_copy (m : DensityMinimum G S) (yw : y ∈ W) (rs : W.erase y ⊂ S)
    (large : 5 ≤ (W.erase y).card) (lo : degIn H W y = 4)
    (le : ∀ u ∈ W.erase y, ∀ v ∈ W.erase y, H.Adj u v → G.Adj u v)
    (ore : FiveOreOn H W) : False := by
  have val := potential_erase H yw
  rw [lo,ore.potential_five] at val
  have small : potential G (W.erase y) ≤ 12 := by
    have := potential_mono_edges (W.erase y) le
    omega
  have full {u v : V} (hu : u ∈ W.erase y) (hv : v ∈ W.erase y) (e : G.Adj u v) :
      H.Adj u v := by
    by_contra no
    have := potential_strict_edges le hu hv e no
    have := m.ten rs large
    omega
  have ok : TenOn H (W.erase y) := (m.ten_on rs).transfer Subset.rfl le
  obtain ⟨Q,qr,four,c,low⟩ := ore.avoid_vertex yw ok
  have cl : CliqueOn G Q := fun u hu v hv ne => le u (qr hu) v (qr hv) (c u hu v hv ne)
  have border_bound := m.border_four rs large small qr cl four
  have incl : Q \ (Q ∩ border G S (W.erase y)) ⊆ Q.filter fun v => degIn G S v = 4 := by
    intro v hv
    obtain ⟨vq,out⟩ := mem_sdiff.mp hv
    have vs := rs.1 (qr vq)
    have anchor : anchors G S v ⊆ anchors H W v := by
      intro u hu
      obtain ⟨us,e⟩ := mem_anchors.mp hu
      have ur : u ∈ W.erase y := by
        by_contra no
        exact out (mem_inter.mpr ⟨vq,mem_border.mpr
          ⟨qr vq,u,mem_sdiff.mpr ⟨us,no⟩,e⟩⟩)
      exact mem_anchors.mpr ⟨(mem_erase.mp ur).2,full (qr vq) ur e⟩
    exact mem_filter.mpr ⟨vq,le_antisymm ((card_le_card anchor).trans (low v vq).le)
      (m.critical.min_degree vs)⟩
  have upper := (card_le_card incl).trans (m.unique Q (qr.trans rs.1) four cl)
  have bound := card_le_card_sdiff_add_card (s := Q) (t := Q ∩ border G S (W.erase y))
  omega

/-- The second structural hypothesis for discharging. -/
theorem covered (m : DensityMinimum G S) :
    ∀ u ∈ S, ∀ v ∈ S, degIn G S u = 4 → degIn G S v = 4 → G.Adj u v →
    ∃ Q ⊆ S, Q.card = 4 ∧ CliqueOn G Q ∧ u ∈ Q := by
  classical
  intro x hx y hy lx ly xy
  obtain ⟨W,ws,H,le,cr,_⟩ := exists_criticalOn (m.critical.clone_bad hx hy lx ly xy)
  have yw : y ∈ W := by
    by_contra no
    have ss := (ssubset_iff_of_subset ws).mpr ⟨y,hy,no⟩
    have ne {v} (hv : v ∈ W) : v ≠ y := fun e => no (e ▸ hv)
    exact cr.bad (colOn_of_subgraph (m.critical.colour_proper ss) Subset.rfl
      (fun _ hu _ hv e => (cloneAt_outside (ne hu) (ne hv)).mp (le e)))
  have t := cr.clone_twins ws le hy lx xy yw
  have rs : W.erase y ⊂ S := Finset.ssubset_of_ssubset_of_subset (erase_ssubset yw) ws
  have edges (u) (hu : u ∈ W.erase y) (v) (hv : v ∈ W.erase y) (e : H.Adj u v) : G.Adj u v :=
    (cloneAt_outside (mem_erase.mp hu).1 (mem_erase.mp hv).1).mp (le e)
  have size := card_erase_of_mem yw
  by_cases five : W.card = 5
  · refine ⟨W.erase y,rs.1,by omega,?_,mem_erase.mpr ⟨xy.ne,t.hx⟩⟩
    intro u hu v hv ne
    exact edges u hu v hv (cr.five_clique five u (mem_erase.mp hu).2 v (mem_erase.mp hv).2 ne)
  have large : 5 ≤ (W.erase y).card := by have := cr.order_ge; omega
  have val := potential_erase H yw
  rw [t.ly] at val
  have mono := potential_mono_edges (W.erase y) edges
  have tie (eq : W.card = S.card) : potential G S ≤ potential H W := by
    have same := eq_of_subset_of_card_le ws eq.ge
    have original := potential_erase G hy
    rw [ly] at original
    rw [same] at mono val ⊢
    omega
  have bound := m.twins_bound cr t (card_le_card ws) tie
  have lower := m.ten rs large
  have ore : FiveOreOn H W := bound.resolve_right (by omega)
  exact (m.no_ore_copy yw rs large t.ly edges ore).elim

end BK9.V3.DensityMinimum
