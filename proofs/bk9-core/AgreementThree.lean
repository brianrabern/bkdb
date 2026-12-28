import AgreementSolo

/-! A single connected piece cannot veto the three ways of changing one
of three agreeing vertices, if one vertex has just one contact. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest Function
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {R T D : Finset V} {x y z : V} {c : V → ℕ} {b : ℕ}

namespace Piece
variable (p : Piece G R T D)
include p

theorem three (mx : x ∈ R \ T) (my : y ∈ R \ T) (mz : z ∈ R \ T)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (dx : degIn G D x = 1) (eq : c x = c y) (eq' : c x = c z)
    (bound : b < 4) (ne : b ≠ c x)
    (fx : ¬ ListCol G D (residual G R T (update c x b)))
    (fy : ¬ ListCol G D (residual G R T (update c y b)))
    (fz : ¬ ListCol G D (residual G R T (update c z b))) : False := by
  let L (v) := residual G R T (update c v b)
  have fixed (v w) (e : c x = c v) (f : c x = c w) : Column.Fixed D (L v) (L w) b (c x) := by
    intro i _ k o d
    have keep {u} (a : c x = c u) :
        k ∈ L u i ↔ k ∈ residual G R T c i := by
      simp only [L,residual,left,mem_sdiff,mem_image]
      apply and_congr_right
      intro _
      apply not_congr
      apply exists_congr
      intro j
      by_cases g : j = u
      · simp [g,← a,o.symm,d.symm]
      simp [g]
    exact (keep e).trans (keep f).symm
  have one := Column.noSolo (L := L x) (M := L y) (N := L z)
    ⟨fun _ m => p.room _ m,fx⟩ ⟨fun _ m => p.room _ m,fy⟩ ⟨fun _ m => p.room _ m,fz⟩
    (fixed x y rfl eq) (fixed y z eq eq') ne p.cn
  have test {i v} (m : v ∈ R \ T) (e : c x = c v) :
      b ∈ L v i ↔ ¬ G.Adj v i ∧ b ∉ (anchors G (R \ T) i).image c := by
    constructor
    · intro g
      have h := (mem_sdiff.mp g).2
      refine ⟨fun a => h (mem_image.mpr ⟨v,mem_anchors.mpr ⟨m,a.symm⟩,update_self ..⟩),?_⟩
      intro r
      obtain ⟨j,k,l⟩ := mem_image.mp r
      have n : j ≠ v := by rintro rfl; exact ne (e.trans l).symm
      exact h (mem_image.mpr ⟨j,k,by rwa [update_of_ne n]⟩)
    rintro ⟨a,h⟩
    refine mem_sdiff.mpr ⟨mem_range.mpr bound,fun r => ?_⟩
    obtain ⟨j,k,l⟩ := mem_image.mp r
    have n : j ≠ v := by rintro rfl; exact a (mem_anchors.mp k).2.symm
    rw [update_of_ne n] at l
    exact h (mem_image.mpr ⟨j,k,l⟩)
  have odd {i} (m : i ∈ D) : Column.oddAt b (L x) (L y) (L z) i ↔ G.Adj x i := by
    have hit {v} (n : v ∈ R \ T) (a : G.Adj v i) : v ∈ anchors G (R \ T) i :=
      mem_anchors.mpr ⟨n,a.symm⟩
    have dis : G.Adj y i → ¬ G.Adj z i := fun a g =>
      yz (p.inj fx m (hit my a) (hit mz g) (by simp [xy.symm,xz.symm,← eq,← eq']))
    rw [Column.oddAt,test mx rfl,test my eq,test mz eq']
    constructor
    · tauto
    intro a
    have sy : ¬ G.Adj y i := fun g =>
      xy (p.inj fz m (hit mx a) (hit my g) (by simp [xz,yz,eq]))
    have sz : ¬ G.Adj z i := fun g =>
      xz (p.inj fy m (hit mx a) (hit mz g) (by simp [xy,yz.symm,eq']))
    have free : b ∉ (anchors G (R \ T) i).image c := by
      intro r
      obtain ⟨j,k,l⟩ := mem_image.mp r
      have n : j ≠ x := by rintro rfl; exact ne l.symm
      exact n (p.inj fx m k (hit mx a) (by rw [update_of_ne n,update_self,l]))
    tauto
  obtain ⟨i,m,e⟩ := degIn_pos_iff.mp (show 0 < degIn G D x by omega)
  obtain ⟨j,n,k,r⟩ := one _ m ((odd m).mpr e)
  exact k (card_le_one.mp dx.le _ (mem_anchors.mpr ⟨n,(odd n).mp r⟩) _
    (mem_anchors.mpr ⟨m,e⟩))
end Piece
end BK9.V3.Agreement
