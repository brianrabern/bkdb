import AgreementChoice

/-! Two repeated exterior contacts of a low triangle have the same support.
The argument needs only one high contact. -/
namespace BK9.V3.Agreement
open SimpleGraph Finset GallaiForest
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S D : Finset V} {x y u : V}

theorem Least.crossed (h : Least G S) (low : D ⊆ lowPart G 4 S) (sz : D.card = 3)
    (cl : CliqueOn G D) (hx : HighAt G S x) (xo : x ∉ D) (dx : 2 ≤ degIn G D x)
    (ym : y ∈ S \ D) (xy : x ≠ y) (dy : 2 ≤ degIn G D y)
    (um : u ∈ D) (yu : G.Adj y u) : G.Adj x u := by
  by_contra miss
  have ds : D ⊆ S := low.trans (filter_subset ..)
  have xm := mem_sdiff.mpr (show x ∈ S ∧ x ∉ D from ⟨hx.1,xo⟩)
  have sum (v) := degIn_union (G := G) (disjoint_sdiff (s := D) (t := S)) v
  simp only [union_sdiff_of_subset ds] at sum
  have rowsize : 1 < #(anchors G (S \ D) u) := by
    change 1 < degIn G (S \ D) u
    have := cl.degIn_add_one um
    have := (mem_filter.mp (low um)).2
    have := sum u
    omega
  obtain ⟨s,sm,sy⟩ := exists_mem_ne rowsize y
  obtain ⟨sr,us⟩ := mem_anchors.mp sm
  have xs : x ≠ s := by rintro rfl; exact miss us.symm
  have all : anchors G D x = D.erase u := by
    apply eq_of_subset_of_card_le _ (by rw [card_erase_of_mem um,sz]; exact dx)
    intro v m
    exact mem_erase.mpr ⟨by rintro rfl; exact miss (mem_anchors.mp m).2,(mem_anchors.mp m).1⟩
  obtain ⟨w,wm,wu⟩ := exists_mem_ne (show 1 < #(anchors G D y) from dy) u
  obtain ⟨wd,yw⟩ := mem_anchors.mp wm
  have xw := (mem_anchors.mp (show w ∈ anchors G D x by rw [all]; exact mem_erase.mpr ⟨wu,wd⟩)).2
  have dn := card_pos.mp (show 0 < D.card by omega)
  have a : ForcedPair G (S \ D) x s := by
    refine ⟨xm,sr,xs,fun c hc => ?_⟩
    obtain ⟨C,k,rows⟩ := h.crit.cycle_contacts low (clique_two_conn cl)
      dn (fun i m => by have := cl.degIn_add_one m; omega) hc
    have hit {v i} (m : i ∈ D) (n : v ∈ S \ D) (e : G.Adj v i) : c v ∈ C := by
      rw [← rows i m]
      exact mem_image.mpr ⟨v,mem_anchors.mpr ⟨n,e.symm⟩,rfl⟩
    have l : c x ≠ c y := fun eq => xy (h.crit.no_repetition low (clique_two_conn cl).1 hc wd (mem_anchors.mpr ⟨xm,xw.symm⟩)
      (mem_anchors.mpr ⟨ym,yw.symm⟩) eq)
    have r : c s ≠ c y := fun eq => sy (h.crit.no_repetition low (clique_two_conn cl).1 hc um sm (mem_anchors.mpr ⟨ym,yu.symm⟩) eq)
    have one : #(C.erase (c y)) ≤ 1 := by rw [card_erase_of_mem (hit um ym yu),k]
    exact card_le_one.mp one _ (mem_erase.mpr ⟨l,hit wd xm xw⟩)
      _ (mem_erase.mpr ⟨r,hit um sr us.symm⟩)
  have sub := sdiff_ssubset ds dn
  have ss := (mem_sdiff.mp sr).1
  have := sum x
  have := sum s
  have := hx.2
  have := h.frame.cap s ss
  have : 0 < degIn G D s := degIn_pos_iff.mpr ⟨u,um,us.symm⟩
  by_cases high : degIn G S s = 5
  · exact h.non (forced_ore h.crit h.frame h.ih sub hx ⟨ss,high⟩ (by omega) (by omega) a)
  obtain ⟨c,g,d⟩ := h.flexible sub xm sr xs (by omega) (by omega)
  exact d (a.2.2.2 c g)

end BK9.V3.Agreement
