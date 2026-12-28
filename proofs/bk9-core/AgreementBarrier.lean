import AgreementLift

/-! The color that changes at a single contact must pass every cut vertex. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
open Reopen.Door.Clear.Tri Reopen.Door.Clear.Tri.Signed
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {R T D A B : Finset V} {x y z i : V} {c d : V → ℕ}

theorem Piece.barrier (p : Piece G R T D) (s : SplitAt G D A B i)
    (mx : x ∈ R \ T) (dx : degIn G A x = 1) (dy : degIn G A y = 0)
    (zm : z ∈ Common.off R T x y) (hit : c x = c z) (miss : d x ≠ c z)
    (hc : FourOn G (R \ T) c) (same : ∀ w ∈ Common.off R T x y, d w = c w)
    (bc : ¬ ListCol G D (residual G R T c)) (bd : ¬ ListCol G D (residual G R T d))
    (e : G.Adj i z) : False := by
  let L := residual G R T c
  let M := residual G R T d
  have g : Column.Stuck G D L := ⟨fun _ m => p.room c m,bc⟩
  have f : Column.Stuck G D M := ⟨fun _ m => p.room d m,bd⟩
  have no {j} (m : j ∈ A) : ¬ G.Adj y j := fun a =>
    (show 0 < degIn G A y from degIn_pos_iff.mpr ⟨j,m,a⟩).ne' dy
  have cnt : Column.count A L M (c z) = 1 := by
    rw [← dx,Column.count,degIn,anchors,card_filter]
    apply sum_congr rfl
    intro j m
    have keep {v} (l : v ∈ anchors G (R \ T) j) (n : v ≠ x) : d v = c v :=
      same v (mem_sdiff.mpr ⟨(mem_anchors.mp l).1,by
        have ny : v ≠ y := by rintro rfl; exact no m (mem_anchors.mp l).2.symm
        simp [n,ny]⟩)
    by_cases a : G.Adj x j
    · have u : x ∈ anchors G (R \ T) j := mem_anchors.mpr ⟨mx,a.symm⟩
      have o : c z ∉ L j := fun h => (mem_sdiff.mp h).2 (mem_image.mpr ⟨x,u,hit⟩)
      have t : c z ∈ M j := by
        refine mem_sdiff.mpr ⟨mem_range.mpr (hc.bound _ (mem_sdiff.mp zm).1),fun h => ?_⟩
        obtain ⟨v,l,r⟩ := mem_image.mp h
        have ne : v ≠ x := by rintro rfl; exact miss r
        exact ne (p.inj bc (s.sub m) l u ((keep l ne).symm.trans (r.trans hit.symm)))
      simp [Column.bit,o,t,a]
    have eq : c z ∈ (anchors G (R \ T) j).image c ↔ c z ∈ (anchors G (R \ T) j).image d := by
      simp only [mem_image]
      apply exists_congr
      intro v
      apply and_congr_right
      intro l
      rw [keep l (by rintro rfl; exact a (mem_anchors.mp l).2.symm)]
    simp [Column.bit,L,M,residual,left,eq,a]
  have sameCount : Column.count A (restrictAt G A L i) (restrictAt G A M i) (c z) =
      Column.count A L M (c z) := by
    apply sum_congr rfl
    intro j _
    by_cases n : j = i
    · subst j
      have u : z ∈ anchors G (R \ T) i := mem_anchors.mpr ⟨(mem_sdiff.mp zm).1,e⟩
      have a : c z ∉ L i := fun h => (mem_sdiff.mp h).2 (mem_image.mpr ⟨z,u,rfl⟩)
      have b : c z ∉ M i := fun h => (mem_sdiff.mp h).2 (mem_image.mpr ⟨z,u,same z zm⟩)
      simp [Column.bit,restrictAt,blocked,a,b]
    simp [Column.bit,restrictAt,n]
  have r := Column.sharp (g.side s p.cn) (f.side s p.cn) (s.conn p.cn) _ (.inl (sameCount.trans cnt))
  omega

end BK9.V3.Agreement
