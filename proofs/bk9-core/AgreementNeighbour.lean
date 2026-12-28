import AgreementEdgeResult

/-! Either a connected low deletion leaves the remaining neighbors
of a low vertex joined around it, or we can start the triple descent. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S R W D A : Finset V} {x y z i u v : V} {c : V → ℕ}


omit [Fintype V] in
theorem neighboursRainbow (h : CriticalOn G S) (lx : x ∈ lowPart G 4 S)
    (inc : A ⊆ anchors G (S.erase x) x) : RainbowOn G (S.erase x) A := by
  refine ⟨fun _ m => (mem_anchors.mp (inc m)).1,?_⟩
  have cn : ConnOn G {x} := by
    intro i m j n
    rw [mem_singleton.mp m,mem_singleton.mp n]
  intro c g
  rw [← sdiff_singleton_eq_erase] at g inc
  have r := h.no_repetition (singleton_subset_iff.mpr lx) cn g (mem_singleton_self x)
  exact fun _ m _ n e => r (inc m) (inc n) e

omit [Fintype V] in
theorem balancedNeighbours (h : CriticalOn G S) (low : D ⊆ lowPart G 4 S)
    (cn : ConnOn G D) (lx : x ∈ lowPart G 4 S) (a : x ∈ S \ D)
    {L B : Finset V} (l : 1 < L.card) (r : 1 < B.card)
    (inc : L ∪ B ⊆ anchors G ((S \ D).erase x) x) :
    Between G ((S \ D).erase x) L B := by
  have eq : (S \ D).erase x = S.erase x \ D := by ext; simp; tauto
  rw [eq] at inc ⊢
  have sub : D ⊆ S.erase x := fun _ m => mem_erase.mpr
    ⟨by rintro rfl; exact (mem_sdiff.mp a).2 m,(mem_filter.mp (low m)).1⟩
  have pin := neighboursRainbow h lx (A := L ∪ B) (by
    intro i m
    obtain ⟨k,e⟩ := mem_anchors.mp (inc m)
    exact mem_anchors.mpr ⟨(mem_sdiff.mp k).1,e⟩)
  exact pin.balanced (h.vertex _ (mem_sdiff.mp a).1) l r sub cn
    (fun _ m => (degIn_mono (erase_subset ..) _).trans (mem_filter.mp (low m)).2.le)
    (fun _ m => (mem_anchors.mp (inc m)).1)

omit [Fintype V] in
theorem bridge_of_split (h : CriticalOn G S) (low : D ⊆ lowPart G 4 S)
    (cn : ConnOn G D) (lx : x ∈ lowPart G 4 S) (a : x ∈ S \ D)
    (m : u ∈ anchors G ((S \ D).erase x) x) (n : v ∈ anchors G ((S \ D).erase x) x)
    (sep : ¬ Reach G ((S \ D).erase x) u v) :
    ∃ y ∈ anchors G ((S \ D).erase x) x, SplitEdge G S D x y := by
  let W := (S \ D).erase x
  let N := anchors G W x
  let side (i : V) := N.filter fun j => Reach G W i j
  by_contra! no
  have big {i} (k : i ∈ N) : 1 < (side i).card := by
    by_contra! small
    apply no _ k
    apply bridge_of_single a (mem_anchors.mp k).1
    exact fun _ t p => card_le_one.mp small _ (mem_filter.mpr ⟨t,p⟩) _
      (mem_filter.mpr ⟨k,.refl⟩)
  obtain ⟨i,b,j,d,p⟩ := balancedNeighbours h low cn lx a (big m) (big n)
    (union_subset (filter_subset ..) (filter_subset ..))
  exact sep (((mem_filter.mp b).2.trans p).trans
    (Reach.symm (mem_filter.mp d).2 (mem_anchors.mp n).1))

def Around (G : SimpleGraph V) [DecidableRel G.Adj] (S D : Finset V) (x : V) :=
  ∀ u ∈ anchors G ((S \ D).erase x) x, ∀ v ∈ anchors G ((S \ D).erase x) x,
    Reach G ((S \ D).erase x) u v

theorem Least.aroundOrPins (h : Least G S) (low : D ⊆ lowPart G 4 S)
    (cn : ConnOn G D) (lx : x ∈ lowPart G 4 S) (a : x ∈ S \ D) :
    Around G S D x ∨ ∃ W, MinimalPins G S W := by
  by_cases k : Around G S D x
  · exact .inl k
  unfold Around at k
  push Not at k
  obtain ⟨_,m,_,n,sep⟩ := k
  obtain ⟨y,b,e⟩ := bridge_of_split h.crit low cn lx a m n sep
  obtain ⟨ym,xy⟩ := mem_anchors.mp b
  exact .inr (h.bridgePins low cn lx a (mem_erase.mp ym).2 xy e)

end BK9.V3.Agreement
