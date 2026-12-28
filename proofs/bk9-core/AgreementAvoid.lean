import AgreementBarrier

/-! In either one of two separated links, the third agreeing vertex
misses every vertex needed to connect the two ends. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
open Reopen.Door.Clear.Tri
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S R T D U : Finset V} {F : Finset (Finset V)} {x y z i : V} {c d : V → ℕ}

def Essential (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (x y i : V) :=
  ∀ A ⊆ D.erase i, ConnOn G A → 0 < degIn G A x → 0 < degIn G A y → False

theorem Piece.avoid (p : Piece G R T D) (m : i ∈ D) (needed : Essential G D x y i)
    (mx : x ∈ R \ T) (my : y ∈ R \ T) (dx : degIn G D x = 1)
    (zm : z ∈ Common.off R T x y) (hit : c x = c z) (miss : d x ≠ c z) (dy : d y = c z)
    (hc : FourOn G (R \ T) c) (same : ∀ w ∈ Common.off R T x y, d w = c w)
    (bc : ¬ ListCol G D (residual G R T c)) (bd : ¬ ListCol G D (residual G R T d)) :
    ¬ G.Adj i z := by
  intro e
  have u : z ∈ anchors G (R \ T) i := mem_anchors.mpr ⟨(mem_sdiff.mp zm).1,e⟩
  have out := (mem_sdiff.mp zm).2
  simp only [mem_insert,mem_singleton,not_or] at out
  have l : ¬ G.Adj x i := fun g => out.1 (p.inj bc m u (mem_anchors.mpr ⟨mx,g.symm⟩) hit.symm)
  have r : ¬ G.Adj y i := fun g =>
    out.2 (p.inj bd m u (mem_anchors.mpr ⟨my,g.symm⟩) ((same z zm).trans dy.symm))
  obtain ⟨v,n,a⟩ := degIn_pos_iff.mp (show 0 < degIn G D x by omega)
  have k : v ∈ D.erase i := mem_erase.mpr ⟨fun t => l (t ▸ a),n⟩
  let C := region G (D.erase i) v
  have t : 0 < degIn G C x := degIn_pos_iff.mpr ⟨v,inRegion.mpr .refl,a⟩
  have s := cutAt (G := G) m k
  apply p.barrier s mx _ _ zm hit miss hc same bc bd e
  · exact Nat.le_antisymm ((degIn_mono s.sub _).trans dx.le)
      (t.trans_le (degIn_mono (subset_insert ..) _))
  apply Nat.eq_zero_of_not_pos
  intro h
  obtain ⟨w,b,g⟩ := degIn_pos_iff.mp h
  exact needed C (regionSub k) (linked k) t (degIn_pos_iff.mpr
    ⟨w,(mem_insert.mp b).resolve_left (fun d => r (d ▸ g)),g⟩)

theorem Bundle.avoid (p : Bundle G R T F x y)
    (br : Breaks G R x y)
    (dx : degIn G R x ≤ 4) (dy : degIn G R y ≤ 4)
    (a : ForcedPair G R x y) (zm : z ∈ Common.off R T x y) (pin : ForcedPair G R x z)
    (two : F = {D,U}) (ne : D ≠ U) (m : i ∈ D) (needed : Essential G D x y i) :
    ¬ G.Adj i z := by
  have n : D ∈ F := two.symm ▸ mem_insert_self ..
  have dom : R \ T ⊆ R \ D := sdiff_subset_sdiff (Finset.Subset.refl _) (p.piece D n).inside
  obtain ⟨c,g,diff⟩ := br.remove ((p.piece D n).inside.trans p.sub) (p.first _ n)
  have hc := g.restrict dom (fun _ _ _ _ e => e)
  obtain ⟨d,hd,l,r,keep,bd⟩ := p.reverseFail dx dy a zm pin two ne g diff
  have bc := p.mustFail n a g diff
  have sz : F.card = 2 := by rw [two,card_pair ne]
  rcases p.oneOf br dx dy a zm pin sz hc diff with f|f
  · exact (p.piece D n).avoid m needed p.mx p.my (p.first _ n) zm f
      (by rw [l,← f]; exact diff.symm) (r.trans f) hc keep bc bd
  have e := keep z zm
  exact (p.piece D n).avoid m needed p.mx p.my (p.first _ n) zm
    (l.trans (f.trans e.symm)) (by rwa [e,← f]) (f.trans e.symm) hd
    (fun w k => (keep w k).symm) bd bc
end BK9.V3.Agreement
