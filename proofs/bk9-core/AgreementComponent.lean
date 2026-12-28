import AgreementChoice

/-! Without high fours, the triangle is an entire low component. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S U : Finset V} {x : V}

/-- In the absence of high four-cliques, a high can touch a connected
set of lows three times only when the whole set is a triangle. -/
theorem Least.whole (h : Least G S)
    (small : ∀ A : Finset V, (∀ v ∈ A, HighAt G S v) → CliqueOn G A → A.card ≠ 4)
    (low : U ⊆ lowPart G 4 S) (cn : ConnOn G U) (hx : HighAt G S x)
    (d : 3 ≤ degIn G U x) : U.card = 3 ∧ CliqueOn G U ∧ ∀ i ∈ U, G.Adj x i := by
  have out : x ∉ U := by
    intro m
    have := (mem_filter.mp (low m)).2
    have := hx.2
    omega
  obtain ⟨p,y,_,_,_,_,_,_,_,_,rule⟩ := h.trio low cn (mem_sdiff.mpr ⟨hx.1,out⟩) d
  have eq : anchors G U x = U := by
    apply Subset.antisymm (filter_subset ..)
    intro j m
    by_contra no
    obtain ⟨i,k,v,n,o,e⟩ := exists_crossing cn (show anchors G U x ⊆ U from filter_subset ..)
      (card_pos.mp (by rw [p.size]; decide)) m no
    have mate : v ∈ mates G S (anchors G U x) x := mem_erase.mpr
      ⟨fun eq => out (eq ▸ n),mem_biUnion.mpr
        ⟨i,k,mem_anchors.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp (low n)).1,o⟩,e⟩⟩⟩
    obtain ⟨Q,hi,sz,cl,_⟩ := (rule v mate (low n)).1
    exact small Q hi cl sz
  exact ⟨eq ▸ p.size,eq ▸ p.cl,fun i m => p.all i (eq.symm ▸ m)⟩

end BK9.V3.Agreement
