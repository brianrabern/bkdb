import AgreementNeighbour

/-! Every high clique at a low with at least three high neighbors
must also meet a different component of lows. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S R W D A : Finset V} {x y z i u v : V} {c : V → ℕ}

open Static

omit [Fintype V] in
theorem Least.parts (h : Least G S) : Disjoint (lowPart G 4 S) (highs G S) ∧
    lowPart G 4 S ∪ highs G S = S := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro i m n
    have := (mem_filter.mp m).2
    have := (mem_filter.mp n).2
    omega
  apply Subset.antisymm (union_subset (filter_subset ..) (filter_subset ..))
  intro i m
  have := h.frame.cap _ m
  have := h.crit.min_degree m
  simp only [mem_union,mem_filter,m,true_and]
  omega

theorem Least.thinAtFork (h : Least G S) (lx : x ∈ lowPart G 4 S)
    (many : 3 ≤ degIn G (highs G S) x) (low : D ⊆ lowPart G 4 S) (cn : ConnOn G D)
    (m : x ∈ D) (hy : HighAt G S y) (e : G.Adj x y) : degIn G D y ≤ 2 := by
  have sum := degIn_union (G := G) h.parts.1 x
  rw [h.parts.2,(mem_filter.mp lx).2] at sum
  have o : y ∉ D := fun k => Finset.disjoint_left.mp h.parts.1 (low k) (mem_filter.mpr hy)
  by_contra! large
  obtain ⟨three,cl⟩ := h.contactClique low cn (mem_sdiff.mpr ⟨hy.1,o⟩) large
  have xm := mem_anchors.mpr (And.intro m e.symm)
  have le := degIn_mono (G := G)
    (show anchors G D y ⊆ lowPart G 4 S from (filter_subset ..).trans low) x
  have eq := cl.degIn_add_one xm
  unfold degIn at three
  omega

omit [Fintype V] in
theorem outsidePath (h : CriticalOn G S) (low : D ⊆ lowPart G 4 S) (cn : ConnOn G D)
    (m : x ∈ D) (a : y ∈ anchors G (S \ D) x) (b : z ∈ anchors G (S \ D) x) :
    Reach G (S \ D) y z := by
  by_contra sep
  obtain ⟨c,l,r⟩ := h.colour_proper (sdiff_ssubset (low.trans (filter_subset ..)) ⟨x,m⟩)
  have hc : FourOn G (S \ D) c := ⟨l,r⟩
  have g := swapShore hc y (l _ (mem_anchors.mp a).1) (l _ (mem_anchors.mp b).1)
  have eq : y = z := h.no_repetition low cn g m a b (by
    simp only [ite_eq_left (show Reach G (S \ D) y y from .refl),ite_eq_right sep,
      Equiv.swap_apply_left])
  exact sep (eq ▸ .refl)

theorem Least.shared (h : Least G S) (lx : x ∈ lowPart G 4 S)
    (many : 3 ≤ degIn G (highs G S) x) (low : D ⊆ lowPart G 4 S) (cn : ConnOn G D)
    (m : x ∈ D) (hy : HighAt G S y) (e : G.Adj x y) :
    ∃ i ∈ lowPart G 4 S, i ∉ D ∧ ∃ u, HighAt G S u ∧ Near G y u ∧ G.Adj u i := by
  have out {j} (hj : HighAt G S j) : j ∈ S \ D := mem_sdiff.mpr
    ⟨hj.1,fun n => Finset.disjoint_left.mp h.parts.1 (low n) (mem_filter.mpr hj)⟩
  by_cases far : ∃ z ∈ anchors G (highs G S) x, ¬ Near G y z
  · obtain ⟨z,k,d⟩ := far
    obtain ⟨zm,g⟩ := mem_anchors.mp k
    have p := outsidePath h.crit low cn m (mem_anchors.mpr ⟨out hy,e⟩)
      (mem_anchors.mpr ⟨out (mem_filter.mp zm),g⟩)
    obtain ⟨i,n,o,u,_,a,b,c⟩ := leaveClique h.frame hy (out hy) p
      (fun k => d (.inl k)) (fun k => d (.inr k))
    have q := (mem_sdiff.mp n).1
    rw [← h.parts.2] at q
    exact ⟨i,(mem_union.mp q).resolve_right (fun t => o (mem_filter.mp t)),
      (mem_sdiff.mp n).2,u,a,b,c⟩
  push Not at far
  have one : degIn G (highs G S) y ≤ 2 := by
    by_contra! big
    obtain ⟨T,t,sz⟩ := exists_subset_card_eq big
    have hi {i} (n : i ∈ T) : HighAt G S i := mem_filter.mp (mem_anchors.mp (t n)).1
    have f {i} (n : i ∈ T) := (mem_anchors.mp (t n)).2
    have oy : y ∉ T := fun n => (f n).ne rfl
    have all : ∀ j ∈ insert y T, HighAt G S j := by
      intro j n
      rcases mem_insert.mp n with rfl|k
      · exact hy
      exact hi k
    have cl : CliqueOn G (insert y T) := extend_clique
      (fun _ a _ b d => h.frame.cluster (hi a) (hi b) hy d (f a).symm (f b).symm)
      (fun _ n => f n)
    obtain ⟨j,n,d⟩ := exists_mem_ne (show 1 < #(anchors G (highs G S) x) from
      lt_of_lt_of_le (by decide : 1 < 3) many) y
    have jh : HighAt G S j := mem_filter.mp (mem_anchors.mp n).1
    have yj := (far j n).resolve_left d.symm
    have four : #(insert y T) = 4 := by rw [card_insert_of_notMem oy,sz]
    have jm : j ∈ insert y T := by
      by_contra o
      obtain ⟨i,l⟩ := card_pos.mp (show 0 < T.card by omega)
      exact (f l).ne (h.frame.single all four cl j jh.1 o _ (mem_insert_self ..)
        _ (mem_insert_of_mem l) yj.symm (h.frame.cluster jh (hi l) hy
          (fun k => o (k.symm ▸ mem_insert_of_mem l)) yj.symm (f l).symm))
    exact d (h.frame.single all four cl x (mem_filter.mp lx).1
      (fun k => Finset.disjoint_left.mp h.parts.1 lx (mem_filter.mpr (all _ k)))
      _ jm _ (mem_insert_self ..) (mem_anchors.mp n).2 e)
  have sum := degIn_union (G := G) h.parts.1 y
  rw [h.parts.2,hy.2] at sum
  have thin := h.thinAtFork lx many low cn m hy e
  obtain ⟨i,n,o⟩ := exists_mem_notMem_of_card_lt_card
    (show degIn G D y < degIn G (lowPart G 4 S) y by omega)
  obtain ⟨k,g⟩ := mem_anchors.mp n
  exact ⟨i,k,fun t => o (mem_anchors.mpr ⟨t,g⟩),y,hy,.inl rfl,g⟩

theorem Least.disconnectedLows (h : Least G S) : ¬ConnOn G (lowPart G 4 S) := by
  intro cn
  obtain ⟨x,l,m⟩ := h.fork
  obtain ⟨y,k,e⟩ := degIn_pos_iff.mp (show 0 < degIn G (highs G S) x by omega)
  obtain ⟨_,n,o,_⟩ := h.shared l m Subset.rfl cn l (mem_filter.mp k) e
  exact o n

end BK9.V3.Agreement
