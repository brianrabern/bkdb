import AgreementTwoLow
import StaticColour

/-! A starting point in every least counterexample. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S R W D A : Finset V} {x y z i u v : V} {c : V → ℕ}

open Static

noncomputable def cloud (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) :=
  (highs G S).filter (Near G x)

omit [Fintype V] [DecidableEq V] in
theorem cloud_eq (f : Frame G S) (a : x ∈ highs G S) (b : y ∈ cloud G S x) :
    cloud G S x = cloud G S y := by
  obtain ⟨k,l⟩ := mem_filter.mp b
  rcases l with rfl|e
  · rfl
  have hx : HighAt G S x := mem_filter.mp a
  have hy : HighAt G S y := mem_filter.mp k
  ext u
  simp only [cloud,mem_filter]
  refine and_congr_right fun hu => ?_
  have t : HighAt G S u := mem_filter.mp hu
  have flip {i j : V} : Near G i j → Near G j i :=
    fun r => r.imp Eq.symm Adj.symm
  exact ⟨fun r => flip (across f t hx hy e (flip r)),
    fun r => flip (across f t hy hx e.symm (flip r))⟩

theorem Least.fork (h : Least G S) :
    ∃ v ∈ lowPart G 4 S, 3 ≤ degIn G (highs G S) v := by
  by_contra! thin
  let P := (highs G S).image (cloud G S)
  have self {a} (k : a ∈ highs G S) : a ∈ cloud G S a :=
    mem_filter.mpr ⟨k,.inl rfl⟩
  have hi {Q} (q : Q ∈ P) : ∀ i ∈ Q, HighAt G S i := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp q
    exact fun _ m => mem_filter.mp (mem_filter.mp m).1
  have unique {Q} (q : Q ∈ P) {i} (m : i ∈ Q) : Q = cloud G S i := by
    obtain ⟨a,k,rfl⟩ := mem_image.mp q
    exact cloud_eq h.frame k m
  have cl {Q} (q : Q ∈ P) : CliqueOn G Q := by
    intro i m j n d
    rw [unique q m] at n
    exact (mem_filter.mp n).2.resolve_left d
  have sub {Q} (q : Q ∈ P) : Q ⊆ S := fun _ m => (hi q _ m).1
  apply Static.impossible (G := G) (S := S) (P := P)
  refine { critical := h.crit, nonOre := h.non, cap := h.frame.cap,
           support := fun _ q => sub q, size := ?_, disjoint := ?_, contains := ?_,
           cover := fun a k => ⟨_,mem_image_of_mem _ k,self k⟩,
           star := fun _ q i m _ => cl q i m, separate := ?_, low_cap := ?_,
           clique := fun _ q => cl q, single := ?_ }
  · intro Q q
    by_contra! big
    obtain ⟨T,t,k⟩ := exists_subset_card_eq (show 5 ≤ Q.card from big)
    exact h.noFive (t.trans (sub q)) k (fun _ a _ b => cl q _ (t a) _ (t b))
  · exact fun _ q _ r d => disjoint_left.mpr fun _ m n =>
      d ((unique q m).trans (unique r n).symm)
  · intro Q q
    obtain ⟨a,k,rfl⟩ := mem_image.mp q
    exact ⟨a,self k,k⟩
  · exact fun a k b l e => mem_group.mpr
      ⟨_,mem_image_of_mem _ k,self k,mem_filter.mpr ⟨l,.inr e⟩⟩
  · intro a m
    refine le_trans ?_ (show degIn G (highs G S) a ≤ 2 from Nat.le_of_lt_succ (thin a m))
    apply card_le_card
    intro b n
    obtain ⟨r,e⟩ := mem_anchors.mp n
    exact mem_anchors.mpr ⟨r,e.1⟩
  · intro Q q size a m
    obtain ⟨k,l⟩ := mem_sdiff.mp m
    apply card_le_one.mpr
    intro b r d t
    obtain ⟨bm,e⟩ := mem_anchors.mp r
    obtain ⟨dm,g⟩ := mem_anchors.mp t
    exact h.frame.single (hi q) size (cl q) a k l b bm d dm e g

end BK9.V3.Agreement
