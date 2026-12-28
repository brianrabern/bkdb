import AgreementWholeBlocks

/-! An exact one-set test. No quantification over the colors of
other high vertices occurs in Accept. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S R W D A : Finset V} {x y z i u v : V} {c : V → ℕ}

open Reopen.Door.Clear.Tri Reopen.Door.Clear.Tri.Signed Function
namespace Column
variable {B : Finset V} {w : V → ℤ} {F : ℕ → V → Finset ℕ}

variable {T : Finset V} {p : Finset V → Prop} {k : ℕ}

def colorSet (W : Finset V) (c : V → ℕ) (k : ℕ) := W.filter fun j => c j = k

def Accept (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V)
    (p : Finset V → Prop) (X : Finset V) :=
  (∀ i ∈ D, degIn G X i ≤ 1) ∧ p (D.filter fun i => degIn G X i = 0)

omit [Fintype V] in
theorem untouched (b : k < 4) :
    uses D (residual G S T c) k =
      D.filter fun i => degIn G (colorSet (S \ T) c k) i = 0 := by
  have zero (n : ℕ) : n = 0 ↔ ¬ 0 < n := by omega
  ext i
  simp only [uses,mem_filter,residual,left,mem_sdiff,mem_range,b,true_and,
    zero,degIn_pos_iff,colorSet,mem_image,mem_anchors]
  grind

omit [Fintype V] in
theorem necessary (a : Piece G S T D) (t : Layout G D p)
    (bad : ¬ListCol G D (residual G S T c)) (b : k < 4) :
    Accept G D p (colorSet (S \ T) c k) := by
  constructor
  · intro i m
    apply card_le_one.mpr
    intro j l u n
    obtain ⟨v,e⟩ := mem_anchors.mp l
    obtain ⟨w,g⟩ := mem_anchors.mp n
    obtain ⟨r,h⟩ := mem_filter.mp v
    obtain ⟨s,f⟩ := mem_filter.mp w
    exact a.inj bad m (mem_anchors.mpr ⟨r,e⟩) (mem_anchors.mpr ⟨s,g⟩) (h.trans f.symm)
  rw [← untouched b]
  exact t.fits ⟨fun _ m => a.room c m,bad⟩ k

theorem exactTest (a : Piece G S T D) (t : Layout G D p)
    (seed : ∃ L, Stuck G D L) (full : ∀ i ∈ D, degIn G S i = 4)
    (bd : ∀ i ∈ S \ T, c i < 4) :
    (¬ListCol G D (residual G S T c)) ↔
      ∀ k < 4, Accept G D p (colorSet (S \ T) c k) := by
  refine ⟨fun b _ h => necessary a t b h,?_⟩
  intro ok
  obtain ⟨L,s⟩ := seed
  have hit (k : ℕ) : ∃ M, Stuck G D M ∧
      (k < 4 → uses D M k = uses D (residual G S T c) k) := by
    by_cases b : k < 4
    · obtain ⟨M,h,e⟩ := t.realize s k (ok k b).2
      exact ⟨M,h,fun _ => e.trans (untouched b).symm⟩
    exact ⟨L,s,fun h => (b h).elim⟩
  choose F st col using hit
  have same (i) (m : i ∈ D) : diag F i = residual G S T c i := by
    ext k
    by_cases b : k < 4
    · have e : i ∈ uses D (F k) k ↔ i ∈ uses D (residual G S T c) k := by rw [col k b]
      simpa only [diag,uses,mem_filter,mem_range,b,m,true_and] using e
    simp [diag,residual,left,b]
  have size (i) (m : i ∈ D) : #(diag F i) = degIn G D i := by
    rw [same i m]
    have inj : Set.InjOn c ↑(anchors G (S \ T) i) := by
      intro j r u l e
      obtain ⟨jm,g⟩ := mem_anchors.mp r
      obtain ⟨um,f⟩ := mem_anchors.mp l
      exact card_le_one.mp ((ok (c j) (bd j jm)).1 i m)
        j (mem_anchors.mpr ⟨mem_filter.mpr ⟨jm,rfl⟩,g⟩)
        u (mem_anchors.mpr ⟨mem_filter.mpr ⟨um,e.symm⟩,f⟩)
    have inc : (anchors G (S \ T) i).image c ⊆ range 4 := by
      intro k n
      obtain ⟨j,l,rfl⟩ := mem_image.mp n
      exact mem_range.mpr (bd _ (mem_anchors.mp l).1)
    have eq : anchors G T i = anchors G D i := by
      ext j
      rw [mem_anchors,mem_anchors]
      exact ⟨fun h => ⟨a.closed _ m _ h.1 h.2,h.2⟩,fun h => ⟨a.inside h.1,h.2⟩⟩
    have sum := degIn_union (G := G) (disjoint_sdiff (s := T) (t := S)) i
    rw [union_sdiff_of_subset a.sub,full i m] at sum
    unfold degIn at sum
    rw [eq] at sum
    unfold residual left degIn
    rw [card_sdiff_of_subset inc,card_range,card_image_of_injOn inj]
    omega
  rintro ⟨f,l,g⟩
  have n : D.Nonempty := by
    by_contra e
    apply s.no
    rw [not_nonempty_iff_eq_empty.mp e]
    exact ⟨f,by simp,by simp⟩
  obtain ⟨v,m⟩ := n
  obtain ⟨w,r,_⟩ := rooted a.cn v m 0
  exact recombine r st size ⟨f,fun i h => by rw [same i h]; exact l i h,g⟩

end Column
end BK9.V3.Agreement
