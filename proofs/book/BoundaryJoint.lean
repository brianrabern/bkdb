import BoundaryBasinLaw

/-! # Adjacent departures to different destinations agree at their source -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S L P Q R : Finset V} {x y z : V}
local notation "Hh" => hi G S
local notation "Ll" => lo G S

variable {A B U T H : Finset V} {v : V} {w : V → ℤ}
    {c d f : V → ℕ} {a b : ℕ}

namespace Projection

theorem adjacent (crit : CriticalOn G S) (two : ∀ v ∈ Hh, degIn G Hh v ≤ 2)
    (e : Passage G S D P x) (f : Passage G S D Q y) (diff : P ≠ Q)
    (r : Responsive G P x) (s : Responsive G Q y) (adj : G.Adj x y)
    (b : Balanced G w D) : weight G D w y = weight G D w x := by
  let R := ((S \ D) \ P).erase x
  have a := (mem_filter.mp e.port).1
  have clean (A) (l : Component G Ll A) (m : D ≠ A) (v) (j : v ∈ A) :
      weight G D w v = 0 :=
    sum_eq_zero fun _ k => ite_eq_right fun t =>
      m (e.left.unique l (e.left.closed _ k _ (l.sub j) t) j)
  obtain ⟨u,k,n⟩ := r
  have z (v) (j : v ∈ Q) : weight G P u v = 0 :=
    sum_eq_zero fun _ l => ite_eq_right fun t =>
      diff (e.right.unique f.right (e.right.closed _ l _ (f.right.sub j) t) j)
  have law := eliminate (e.free two) sdiff_subset e.right.sub e.piece.1 e.right.nonempty
    (exterior crit e.left.sub e.left.nonempty b) (clean _ e.right e.ne) k n
  have h : weight G P u y = 0 := by
    apply sum_eq_zero
    intro v j
    apply ite_eq_right
    intro t
    rcases f.cover _ (e.right.sub j) t.symm with l|l
    · exact e.ne (e.left.unique e.right l j)
    exact diff (e.right.unique f.right j l)
  by_contra bad
  have hit : Sensitive G R Q y := by
    refine ⟨_,law,fun v j => ?_,?_⟩
    · have o : ¬G.Adj x v := by
        intro t
        rcases e.cover _ (f.right.sub j) t with l|l
        · exact f.ne (f.left.unique f.right l j)
        exact diff (e.right.unique f.right l j)
      simp [combine,clean Q f.right f.ne _ j,z _ j,o]
    simp only [combine,h,mul_zero,add_zero,ite_eq_left adj]
    rw [mul_comm (weight G D w x),← mul_sub]
    exact mul_ne_zero n (sub_ne_zero.mpr bad)
  have base : Base G S D := ⟨crit,e.left.sub,e.left.nonempty,two⟩
  obtain ⟨c,col⟩ := base.start
  have sub : R ⊆ S \ D := (erase_subset ..).trans sdiff_subset
  have inc : R \ Q ⊆ ((S \ D) \ Q).erase x := fun v j =>
    mem_erase.mpr ⟨(mem_erase.mp (mem_sdiff.mp j).1).1,
      sdiff_subset_sdiff sub (Subset.refl Q) j⟩
  have small : degIn G (R \ Q) y < 2 := by
    have j : x ∈ (S \ D) \ Q :=
      mem_sdiff.mpr ⟨base.outside a,fun g => (mem_sdiff.mp a).2 (f.right.sub g)⟩
    exact ((degIn_mono inc y).trans_lt (degIn_erase_lt j adj.symm)).trans_le (f.free two).2
  have m := (mem_filter.mp f.port).1
  have free : FreeAt G (R \ Q) y := by
    refine ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨adj.ne.symm,mem_sdiff.mpr ⟨base.outside m,
      fun g => (mem_sdiff.mp m).2 (e.right.sub g)⟩⟩,
      fun g => (mem_sdiff.mp m).2 (f.right.sub g)⟩,small.le⟩
  exact small.ne (hit.choices (sub.trans sdiff_subset) f.right.sub f.right.nonempty
    (smaller col sub) free s).1

theorem same_response (crit : CriticalOn G S) (two : ∀ v ∈ Hh, degIn G Hh v ≤ 2)
    (e : Passage G S D P x) (f : Passage G S D Q y) (diff : P ≠ Q)
    (r : Responsive G P x) (s : Responsive G Q y) (adj : G.Adj x y) :
    Responsive G D x ↔ Responsive G D y := by
  constructor
  · rintro ⟨w,b,n⟩
    exact ⟨w,b,by rwa [adjacent crit two e f diff r s adj b]⟩
  rintro ⟨w,b,n⟩
  exact ⟨w,b,by rwa [← adjacent crit two e f diff r s adj b]⟩

#print axioms adjacent
#print axioms same_response
end Projection
end ThreeEdges.Boundary
