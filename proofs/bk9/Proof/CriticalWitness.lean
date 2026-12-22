import BK9.GallaiForest

/-!
# A353 v2 III §4. Subgraph-minimal failures of four-colourability

Keep the witness on a finite set of ambient vertices, so edge deletions and
unions of witnesses do not require relabelling. Edges outside that set are
irrelevant. Both vertex and edge minimality are required.
-/

namespace BK9.V3
open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]

/-- A 5-critical graph on a chosen support in an ambient graph. -/
structure CriticalOn (G : SimpleGraph V) (S : Finset V) : Prop where
  bad : ¬ ColOn G S 4
  vertex : ∀ v ∈ S, ColOn G (S.erase v) 4
  edge : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → ColOn (G.deleteEdges {s(u,v)}) S 4

/-- The version for a graph whose whole vertex type is the witness. -/
abbrev FiveCritical [Fintype V] (G : SimpleGraph V) := CriticalOn G univ

variable {G H : SimpleGraph V} {S T : Finset V}

omit [DecidableEq V] in
theorem colOn_of_subgraph {k : ℕ} (h : ColOn G S k) (sub : T ⊆ S)
    (edges : ∀ u ∈ T, ∀ v ∈ T, H.Adj u v → G.Adj u v) :
    ColOn H T k := by
  obtain ⟨c, bound, proper⟩ := h
  exact ⟨c, fun v hv => bound v (sub hv), fun u hu v hv e =>
    proper u (sub hu) v (sub hv) (edges u hu v hv e)⟩

/-- A critical witness exists whenever a finite graph fails on S. The returned
graph is a subgraph with no edges outside the chosen witness support. -/
theorem exists_criticalOn [Finite V] (h : ¬ ColOn G S 4) :
    ∃ T ⊆ S, ∃ H ≤ G, CriticalOn H T ∧ ∀ ⦃u v⦄, H.Adj u v → u ∈ T ∧ v ∈ T := by
  classical
  let P : Set (SimpleGraph V × Finset V) :=
    {p | p.1 ≤ G ∧ p.2 ⊆ S ∧ ¬ ColOn p.1 p.2 4}
  obtain ⟨⟨H,T⟩, ⟨le, sub, bad⟩, minimal⟩ :=
    P.toFinite.exists_minimal ⟨(G,S), le_rfl, Subset.rfl, h⟩
  have vertex (v) (hv : v ∈ T) : ColOn H (T.erase v) 4 := by
    by_contra no
    have back := minimal (y := (H, T.erase v))
      ⟨le, (erase_subset _ _).trans sub, no⟩ ⟨le_rfl, erase_subset _ _⟩
    exact notMem_erase v T (back.2 hv)
  have edge {u v} (e : H.Adj u v) : ColOn (H.deleteEdges {s(u,v)}) T 4 := by
    by_contra no
    have back := minimal (y := (H.deleteEdges {s(u,v)}, T))
      ⟨(H.deleteEdges_le _).trans le, sub, no⟩ ⟨H.deleteEdges_le _, le_rfl⟩
    exact (deleteEdges_adj.mp (back.1 e)).2 (Set.mem_singleton _)
  refine ⟨T, sub, H, le, ⟨bad, vertex, fun _ _ _ _ e => edge e⟩, ?_⟩
  intro u v e
  by_contra missing
  apply bad
  apply colOn_of_subgraph (edge e) (Subset.rfl)
  intro x hx y hy a
  refine deleteEdges_adj.mpr ⟨a, ?_⟩
  intro eq
  rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp eq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact missing ⟨hx, hy⟩
  · exact missing ⟨hy, hx⟩

namespace CriticalOn

theorem crit (h : CriticalOn G S) : Crit G 4 S := ⟨h.bad, h.vertex⟩

/-- Removing any vertices or internal edges, even simultaneously, permits four
colours. Only domination on surviving vertices is needed. -/
theorem proper (h : CriticalOn G S) (sub : T ⊆ S)
    (edges : ∀ u ∈ T, ∀ v ∈ T, H.Adj u v → G.Adj u v)
    (missing : T ≠ S ∨ ∃ u ∈ S, ∃ v ∈ S, G.Adj u v ∧ ¬ H.Adj u v) :
    ColOn H T 4 := by
  rcases missing with ne | ⟨u, hu, v, hv, e, no⟩
  · obtain ⟨v, hv, absent⟩ := (ssubset_iff_of_subset sub).mp
      (ssubset_of_subset_of_ne sub ne)
    exact colOn_of_subgraph (h.vertex v hv)
      (fun a ha => mem_erase.mpr ⟨fun eq => absent (eq ▸ ha), sub ha⟩) edges
  · apply colOn_of_subgraph (h.edge u hu v hv e) sub
    intro x hx y hy a
    refine deleteEdges_adj.mpr ⟨edges x hx y hy a, ?_⟩
    intro eq
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp eq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact no a
    · exact no a.symm

theorem colour_proper (h : CriticalOn G S) (sub : T ⊂ S) : ColOn G T 4 :=
  h.proper sub.1 (fun _ _ _ _ e => e) (.inl (ne_of_ssubset sub))

/-- If one internal edge is removed, its ends must receive the same colour. -/
theorem equal_after_deletion (h : CriticalOn G S) {u v : V} (hu : u ∈ S) (hv : v ∈ S)
    (e : G.Adj u v) :
    ∃ c : V → ℕ, c u = c v ∧ (∀ x ∈ S, c x < 4) ∧
    ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → s(x,y) ≠ s(u,v) → c x ≠ c y := by
  obtain ⟨c, bound, valid⟩ := h.edge u hu v hv e
  have good (x) (hx : x ∈ S) (y) (hy : y ∈ S) (a : G.Adj x y)
      (diff : s(x,y) ≠ s(u,v)) : c x ≠ c y :=
    valid x hx y hy (deleteEdges_adj.mpr ⟨a, diff⟩)
  refine ⟨c, ?_, bound, good⟩
  by_contra ne
  apply h.bad
  refine ⟨c, bound, fun x hx y hy a => ?_⟩
  by_cases eq : s(x,y) = s(u,v)
  · rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ne
    · exact fun eq => ne eq.symm
  · exact good x hx y hy a eq

theorem colour_five (h : CriticalOn G S) : ColOn G S 5 := by
  obtain ⟨v, hv⟩ := h.crit.nonempty
  obtain ⟨c, bound, valid⟩ := h.vertex v hv
  refine ⟨fun w => if w = v then 4 else c w, ?_, ?_⟩
  · intro x hx
    dsimp only
    split
    · decide
    · exact Nat.lt_succ_of_lt (bound x (mem_erase.mpr ⟨by assumption, hx⟩))
  · intro x hx y hy a
    by_cases fx : x = v <;> by_cases fy : y = v <;> simp only [fx, fy, ↓reduceIte]
    · exact (a.ne (fx.trans fy.symm)).elim
    · exact (bound y (mem_erase.mpr ⟨fy, hy⟩)).ne.symm
    · exact (bound x (mem_erase.mpr ⟨fx, hx⟩)).ne
    · exact valid x (mem_erase.mpr ⟨fx, hx⟩) y (mem_erase.mpr ⟨fy, hy⟩) a

theorem chromatic_five (h : CriticalOn G S) :
    (G.induce (↑S : Set V)).chromaticNumber = 5 :=
  (chromaticNumber_eq_iff_colorable_not_colorable (n := 4)).mpr
    ⟨(colOn_iff G S 5).mp h.colour_five, fun hc => h.bad ((colOn_iff G S 4).mpr hc)⟩

theorem connected (h : CriticalOn G S) : ConnOn G S := h.crit.connOn

variable [DecidableRel G.Adj]

theorem min_degree (h : CriticalOn G S) {v : V} (hv : v ∈ S) :
    4 ≤ degIn G S v := h.crit.le_degIn hv

theorem low_gallai (h : CriticalOn G S) : GallaiOn G (lowPart G 4 S) :=
  lowGallai G 4 S h.crit

open GallaiForest

omit [DecidableRel G.Adj] in
/-- A cut vertex would allow two proper colourings to be glued after swapping
the colours at the cut vertex. -/
theorem two_connected (h : CriticalOn G S) : TwoConnOn G S := by
  classical
  refine ⟨h.connected, ?_⟩
  intro z hz u hu v hv
  by_contra no
  obtain ⟨c, cb, cv⟩ := h.vertex v (mem_erase.mp hv).2
  obtain ⟨d, db, dv⟩ := h.vertex u (mem_erase.mp hu).2
  have uz := (mem_erase.mp hu).1
  have vz := (mem_erase.mp hv).1
  have cz := cb z (mem_erase.mpr ⟨vz.symm, hz⟩)
  have dz := db z (mem_erase.mpr ⟨uz.symm, hz⟩)
  let σ := Equiv.swap (d z) (c z)
  let side (x) := Reach G (S.erase z) u x
  have inside (x) (hx : x ∈ S) (hs : side x) : x ∈ S.erase v :=
    mem_erase.mpr ⟨fun eq => no (eq ▸ hs), hx⟩
  have outside (x) (hx : x ∈ S) (hs : ¬ side x) : x ∈ S.erase u :=
    mem_erase.mpr ⟨fun eq => hs (eq.symm ▸ (show side u from .refl)), hx⟩
  have cross (x) (hx : x ∈ S) (sx : side x) (y) (sy : ¬ side y)
      (hy : y ∈ S) (e : G.Adj x y) : c x ≠ σ (d y) := by
    have eq : y = z := by
      by_contra ne
      exact sy (sx.tail ⟨e, mem_erase.mpr ⟨ne, hy⟩⟩)
    subst y
    rw [show σ (d z) = c z from Equiv.swap_apply_left ..]
    exact cv x (inside x hx sx) z (mem_erase.mpr ⟨vz.symm, hz⟩) e
  apply h.bad
  refine ⟨fun x => if side x then c x else σ (d x), ?_, ?_⟩
  · intro x hx
    by_cases sx : side x
    · simpa only [sx, ↓reduceIte] using cb x (inside x hx sx)
    · simp only [sx, ↓reduceIte, σ, Equiv.swap_apply_def]
      have := db x (outside x hx sx)
      split_ifs <;> omega
  · intro x hx y hy e
    by_cases sx : side x <;> by_cases sy : side y <;> simp only [sx, sy, ↓reduceIte]
    · exact cv x (inside x hx sx) y (inside y hy sy) e
    · exact cross x hx sx y sy hy e
    · exact (cross y hy sy x sx hx e.symm).symm
    · exact σ.injective.ne (dv x (outside x hx sx) y (outside y hy sy) e)

end CriticalOn

theorem FiveCritical.chromatic_number [Fintype V] (h : FiveCritical G) :
    G.chromaticNumber = 5 :=
  (chromaticNumber_eq_iff_colorable_not_colorable (n := 4)).mpr
    ⟨(colOn_univ_iff G 5).mp h.colour_five, fun hc => h.bad ((colOn_univ_iff G 4).mpr hc)⟩

theorem FiveCritical.degree_ge [Fintype V] [DecidableRel G.Adj] (h : FiveCritical G) (v : V) :
    4 ≤ G.degree v := by
  rw [← degIn_univ]
  exact h.min_degree (mem_univ v)

end BK9.V3
