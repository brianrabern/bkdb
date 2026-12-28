import AgreementCover

/-! One protected color per remaining low component. Delete a connected
set D of lows. At every vertex of D the high contacts using unprotected
colors must form a clique. The protected colors are common to all of D. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S R W D A : Finset V} {x y z i u v : V} {c : V → ℕ}

open Static

def FreeContacts (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (c : V → ℕ) (K : Finset ℕ) (x : V) :=
  (anchors G (highs G S) x).filter fun y => c y ∉ K

theorem Least.budget (h : Least G S) (low : D ⊆ lowPart G 4 S) (cn : ConnOn G D)
    (hc : FourOn G (S \ D) c) :
    ∃ K ⊆ range 4, K.card ≤ (components G (lowPart G 4 S \ D)).card ∧
      ∀ x ∈ D, CliqueOn G (FreeContacts G S c K x) := by
  let T := lowPart G 4 S \ D
  have s : T ⊆ S \ D := sdiff_subset_sdiff (filter_subset ..) Subset.rfl
  have lo (i) (m : i ∈ T) : degIn G (S \ D) i ≤ 4 :=
    (degIn_mono sdiff_subset _).trans (mem_filter.mp (mem_sdiff.mp m).1).2.le
  have eq : (S \ D) \ T = highs G S := by
    ext i
    have dis : i ∈ lowPart G 4 S → i ∉ highs G S := fun r => Finset.disjoint_left.mp h.parts.1 r
    have cov : i ∈ S ↔ i ∈ lowPart G 4 S ∨ i ∈ highs G S := by
      exact (congrArg (fun U : Finset V => i ∈ U) h.parts.2.symm).to_iff.trans mem_union
    have g : i ∈ D → i ∈ lowPart G 4 S := fun m => low m
    simp only [T,mem_sdiff,cov]
    tauto
  have a := reserveColours s lo hc
  rw [eq] at a
  obtain ⟨K,k,b,t⟩ := a
  have incl : highs G S ⊆ S \ D := eq ▸ sdiff_subset
  have hi := hc.restrict incl (fun _ _ _ _ e => e)
  refine ⟨K,k,b,?_⟩
  intro i m u n v l ne
  obtain ⟨um,uk⟩ := mem_filter.mp n
  obtain ⟨vm,vk⟩ := mem_filter.mp l
  obtain ⟨p,e⟩ := mem_anchors.mp um
  obtain ⟨q,g⟩ := mem_anchors.mp vm
  by_contra miss
  have sep : ¬Reach G (highs G S) u v := by
    intro path
    obtain ⟨_,r,f,_⟩ := leaveClique h.frame (mem_filter.mp p) p path ne miss
    exact f (mem_filter.mp r)
  have swap := swapShore hi u (hi.bound u p) (hi.bound v q)
  obtain ⟨d,hd,keep⟩ := t _ swap (by
    intro j _ a ma
    have du : a ≠ c u := fun l => uk (l ▸ ma)
    have dv : a ≠ c v := fun l => vk (l ▸ ma)
    split
    · have fixed : Equiv.swap (c u) (c v) a = a := Equiv.swap_apply_of_ne_of_ne du dv
      exact ⟨fun e => (congrArg _ e).trans fixed,
        fun e => (Equiv.swap (c u) (c v)).injective (e.trans fixed.symm)⟩
    exact Iff.rfl)
  have same : d u = d v := by
    rw [keep u p,keep v q]
    simp only [ite_eq_left (show Reach G (highs G S) u u from .refl),ite_eq_right sep,
      Equiv.swap_apply_left]
  exact ne (h.crit.no_repetition low cn hd m (mem_anchors.mpr ⟨incl p,e⟩)
    (mem_anchors.mpr ⟨incl q,g⟩) same)

theorem Least.cost (h : Least G S) (low : D ⊆ lowPart G 4 S) (cn : ConnOn G D)
    (m : x ∈ D) (sub : A ⊆ anchors G (highs G S) x)
    (ind : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → ¬ G.Adj u v) :
    A.card ≤ (components G (lowPart G 4 S \ D)).card + 1 := by
  obtain ⟨c,l,g⟩ := h.crit.colour_proper (sdiff_ssubset (low.trans (filter_subset ..)) ⟨x,m⟩)
  have hc : FourOn G (S \ D) c := ⟨l,g⟩
  obtain ⟨K,_,b,cl⟩ := h.budget low cn hc
  have inj : Set.InjOn c ↑A := by
    have inc : A ⊆ anchors G (S \ D) x := by
      intro j n
      obtain ⟨a,e⟩ := mem_anchors.mp (sub n)
      exact mem_anchors.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp a).1,
        fun i => Finset.disjoint_left.mp h.parts.1 (low i) a⟩,e⟩
    exact fun _ a _ d => h.crit.no_repetition low cn hc m (inc a) (inc d)
  have one : #(A.image c \ K) ≤ 1 := by
    apply card_le_one.mpr
    intro u n v j
    obtain ⟨a,p⟩ := mem_sdiff.mp n
    obtain ⟨d,q⟩ := mem_sdiff.mp j
    obtain ⟨i,r,rfl⟩ := mem_image.mp a
    obtain ⟨w,t,rfl⟩ := mem_image.mp d
    by_contra ne
    have diff : i ≠ w := fun e => ne (congrArg c e)
    exact ind _ r _ t diff (cl x m i (mem_filter.mpr ⟨sub r,p⟩)
      w (mem_filter.mpr ⟨sub t,q⟩) diff)
  have lower := le_card_sdiff K (A.image c)
  rw [card_image_of_injOn inj] at lower
  omega

end BK9.V3.Agreement
