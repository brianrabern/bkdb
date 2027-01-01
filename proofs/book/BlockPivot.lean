import LowComplement

/-! # An articulation outside a low block fixes the opposite contacts -/
namespace ThreeEdges.LowShore
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B D H S T : Finset V} {x y u v z : V} {c : V → ℕ}

/-- The only possible neighbour of A elsewhere in H is x.
For any colour other than the pivot colour, choose its entire
preimage on A. The pivot sees at most two colours there. -/
theorem rename_side (col : FourOn G H c) (hx : x ∈ H)
    (sep : ∀ a ∈ A, ∀ b ∈ H, b ∉ A → G.Adj a b → b = x)
    (few : degIn G A x ≤ 2) {i j : ℕ} (hi : i < 4) (hj : j < 4) (ne : j ≠ c x ∨ i ∉ (anchors G A x).image c) :
    ∃ d, FourOn G H d ∧ (∀ a ∈ H, a ∉ A → d a = c a) ∧
      ∀ a ∈ A, d a = j ↔ c a = i := by
  have perm : ∃ f : Equiv.Perm ℕ, f i = j ∧ (∀ r < 4, f r < 4) ∧
      ∀ a ∈ A, G.Adj x a → f (c a) ≠ c x := by
    have swap4 {r s t : ℕ} (a : r < 4) (b : s < 4) (c : t < 4) :
        Equiv.swap r s t < 4 := by
      simp only [Equiv.swap_apply_def]
      split_ifs <;> assumption
    have cx := col.bound _ hx
    by_cases jj : j = c x
    · subst j
      refine ⟨Equiv.swap i (c x),by simp,fun _ l => swap4 hi cx l,fun a k e t => ?_⟩
      exact (ne.resolve_left (by simp)) (mem_image.mpr
        ⟨a,mem_anchors.mpr ⟨k,e⟩,(Equiv.swap i (c x)).injective (by simpa using t)⟩)
    have bound : (insert i ((anchors G A x).image c)).card < (range 4).card := by
      rw [card_range]
      exact lt_of_le_of_lt (card_insert_le ..) (Nat.succ_lt_succ
        (lt_of_le_of_lt (card_image_le.trans few) (by decide)))
    obtain ⟨b,l,o⟩ := exists_mem_notMem_of_card_lt_card bound
    have hb := mem_range.mp l
    have bi : b ≠ i := fun e => o (mem_insert.mpr (.inl e))
    let f := (Equiv.swap b (c x)).trans (Equiv.swap (Equiv.swap b (c x) i) j)
    have fi : f i = j := by simp [f]
    have fb : f b = c x := by
      have n := (Equiv.swap b (c x)).injective.ne bi
      simp only [Equiv.swap_apply_left] at n
      simp [f,Equiv.swap_apply_of_ne_of_ne n (Ne.symm jj)]
    refine ⟨f,fi,fun _ k => swap4 (swap4 hb cx hi) hj (swap4 hb cx k),fun a k e => ?_⟩
    rw [← fb]
    exact f.injective.ne fun r => o (mem_insert_of_mem
      (mem_image.mpr ⟨a,mem_anchors.mpr ⟨k,e⟩,r⟩))
  obtain ⟨f,fi,bound,safe⟩ := perm
  let d a := if a ∈ A then f (c a) else c a
  have cross (a) (k : a ∈ A) (b') (h : b' ∈ H) (n : b' ∉ A) (e : G.Adj a b') :
      f (c a) ≠ c b' := by
    rw [sep a k b' h n e]
    exact safe a k (by rw [← sep a k b' h n e]; exact e.symm)
  refine ⟨d,⟨?_,?_⟩,fun a _ n => ite_eq_right n,fun a k => ?_⟩
  · intro a k
    unfold d
    split
    · exact bound _ (col.bound _ k)
    exact col.bound _ k
  · intro a k t l e
    unfold d
    split_ifs with p q q
    · exact f.injective.ne (col.valid _ k _ l e)
    · exact cross _ p _ l q e
    · exact (cross _ q _ k p e.symm).symm
    exact col.valid _ k _ l e
  rw [show d a = f (c a) from ite_eq_left k,← fi,f.injective.eq_iff]

/-- A low block presents the same palette, without repetitions,
at every vertex in every exterior colouring. -/
theorem same_palette (h : CriticalOn G S) (low : D ⊆ lowPart G 4 S)
    (cn : TwoConnOn G D) (col : FourOn G (S \ D) c) (i : u ∈ D) (j : v ∈ D) :
    (anchors G (S \ D) u).image c = (anchors G (S \ D) v).image c := by
  obtain ⟨L,k⟩ := h.common_list low cn ⟨u,i⟩ col
  have eq (z) (l : z ∈ D) : (anchors G (S \ D) z).image c = range 4 \ L := by
    rw [← (k z l).1]
    exact (Finset.sdiff_sdiff_eq_self (image_subset_iff.mpr fun a m =>
      mem_range.mpr (col.bound a (mem_anchors.mp m).1))).symm
  rw [eq u i,eq v j]

structure BlockSide (G : SimpleGraph V) [DecidableRel G.Adj] (S D A : Finset V) (x : V) : Prop where
  crit : CriticalOn G S
  low : D ⊆ lowPart G 4 S
  cn : TwoConnOn G D
  sub : A ⊆ S \ D
  pivot : x ∈ S \ D
  off : x ∉ A
  sep : ∀ a ∈ A, ∀ b ∈ S \ D, b ∉ A → G.Adj a b → b = x
  few : degIn G A x ≤ 2
  touch : ∃ u ∈ D, ∃ y ∈ A, G.Adj u y

namespace BlockSide
variable (p : BlockSide G S D A x)
include p

/-- All contacts outside A show the pivot colour, even if the
contact and the pivot are distinct and far apart. -/
theorem locked (col : FourOn G (S \ D) c) (vd : v ∈ D) (k : z ∈ S \ D)
    (out : z ∉ A) (e : G.Adj v z) : c z = c x := by
  by_contra ne
  obtain ⟨u,i,y,l,uy⟩ := p.touch
  have miss (d) (paint : FourOn G (S \ D) d) (same : ∀ a ∈ S \ D, a ∉ A → d a = c a) :
      c z ∈ (anchors G (S \ D) u).image d := by
    rw [same_palette p.crit p.low p.cn paint i vd]
    exact mem_image.mpr ⟨z,mem_anchors.mpr ⟨k,e⟩,same z k out⟩
  obtain ⟨d,t,b,f⟩ := rename_side col p.pivot p.sep p.few
    (col.bound _ (p.sub l)) (col.bound _ k) (.inl ne)
  have must (a) (r : a ∈ anchors G (S \ D) u) (m : c a = c z) : a ∈ A := by
    by_contra n
    have g := b _ (mem_anchors.mp r).1 n
    have eq := p.crit.no_repetition p.low p.cn.1 t i r
      (mem_anchors.mpr ⟨p.sub l,uy⟩) ((g.trans m).trans ((f y l).mpr rfl).symm)
    exact n (eq.symm ▸ l)
  have size : (anchors G A u).card < (range 4).card := by
    rw [card_range]
    by_cases q : u = v
    · subst v
      have dec := degIn_erase_lt (mem_sdiff.mp k).1 e
      rw [(mem_filter.mp (p.low i)).2] at dec
      exact lt_of_le_of_lt (degIn_mono (G := G) (show A ⊆ S.erase z from fun a h =>
        mem_erase.mpr ⟨fun b => out (b ▸ h),(mem_sdiff.mp (p.sub h)).1⟩) u) dec
    obtain ⟨j,h,w,r,_,a⟩ := exists_crossing p.cn.1 (singleton_subset_iff.mpr i)
      (singleton_nonempty _) vd (by simpa using Ne.symm q)
    rw [mem_singleton.mp h] at a
    have dec := degIn_erase_lt (mem_filter.mp (p.low r)).1 a
    rw [(mem_filter.mp (p.low i)).2] at dec
    exact lt_of_le_of_lt (degIn_mono (G := G) (show A ⊆ S.erase w from fun a h =>
      mem_erase.mpr ⟨fun b => (mem_sdiff.mp (p.sub h)).2 (b.symm ▸ r),
        (mem_sdiff.mp (p.sub h)).1⟩) u) dec
  obtain ⟨q,g,n⟩ := exists_mem_notMem_of_card_lt_card ((card_image_le (f := c)).trans_lt size)
  obtain ⟨r,m,a,h⟩ := rename_side col p.pivot p.sep p.few
    (mem_range.mp g) (col.bound _ k) (.inl ne)
  obtain ⟨w,j,o⟩ := mem_image.mp (miss r m a)
  have wa : w ∈ A := by_contra fun b' => b' (must w j
    ((a w (mem_anchors.mp j).1 b').symm.trans o))
  exact n (mem_image.mpr ⟨w,mem_anchors.mpr ⟨wa,(mem_anchors.mp j).2⟩,(h _ wa).mp o⟩)

end BlockSide
end ThreeEdges.LowShore
