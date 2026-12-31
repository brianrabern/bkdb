import BoundaryLocalLaw

/-! # A bypass in the original graph -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S L P Q R : Finset V} {x y z : V}
local notation "Hh" => hi G S
local notation "Ll" => lo G S

variable {A B U T H : Finset V} {v : V} {w : V → ℤ}
    {c d f : V → ℕ} {a b : ℕ}

namespace ReturnTree
variable {C B : Finset (Finset V)}

open Projection

omit [DecidableRel G.Adj] in
theorem compensation (law : Conserved G R w) (p : FourOn G R c) (q : FourOn G R d)
    (i : y ∈ R) (n : w y ≠ 0) (miss : c y ≠ a) (hit : d y = a) :
    ∃ v ∈ R, v ≠ y ∧ w v ≠ 0 ∧ ¬(c v = a ↔ d v = a) := by
  by_contra no
  have h := law _ _ p q _ (q.bound _ i)
  rw [hit] at h
  have same : (∑ v ∈ R.erase y, if c v = a then w v else 0) =
      ∑ v ∈ R.erase y, if d v = a then w v else 0 := by
    apply sum_congr rfl
    intro v j
    by_cases z : w v = 0
    · simp [z]
    have t := mem_erase.mp j
    have eq : c v = a ↔ d v = a := by_contra fun k => no ⟨v,t.2,t.1,z,k⟩
    simp only [eq]
  rw [← sum_erase_add _ _ i,← sum_erase_add _ (fun v => if d v = a then w v else 0) i,
    same,ite_eq_right miss,ite_eq_left hit] at h
  exact n (add_left_cancel h.symm)

theorem Inside.zero (inside : Inside G S B x) (all : ∀ U ∈ B, Component G Ll U)
    (two : ∀ v ∈ Hh, degIn G Hh v ≤ 2) (law : Law G S B w)
    (p : FourOn G (outside S B) c) : w x = 0 := by
  obtain ⟨U,i,W,j,e⟩ := inside
  have sub : outside S B ⊆ (S \ U) \ W := fun v g =>
    let k := out_iff.mp g
    mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨k.1,k.2 _ i⟩,k.2 _ j⟩
  have h := mem_sdiff.mp (mem_filter.mp e.port).1
  have m : x ∈ outside S B :=
    out_iff.mpr ⟨h.1,fun _ o n => h.2 ((all _ o).sub n)⟩
  have le := (degIn_mono sub x).trans (e.free two).2
  by_contra n
  have := (law.1.rainbow p m n (le.trans (by decide))).1
  omega

/-- A crossing link is adjacent to y and therefore cannot account for
a gain at y. A link entirely on the near side has weight zero. -/
theorem far_link (t : Tree G S D C L) (two : ∀ v ∈ Hh, degIn G Hh v ≤ 2)
    (sub : B ⊆ C) (lock : Locked G S C B y) (law : LocalLaw G S B w)
    (p : FourOn G (outside S B) c) (i : v ∈ L) (n : w v ≠ 0) (apart : ¬G.Adj v y) :
    Inside G S (C \ B) v ∧ ∃ x, Inside G S B x ∧ G.Adj x v := by
  obtain ⟨U,j,W,k,e⟩ := t.internal i
  have h : U ∉ B := by
    intro m
    by_cases l : W ∈ B
    · have z : Inside G S B v := ⟨U,m,W,l,passage e⟩
      exact n (z.zero (fun _ g => t.members (sub g)) two law.1 p)
    exact apart (lock U m W k l _ (passage e) e.second).1
  have g : W ∉ B := fun l => apart (lock W l U j h _ (passage e.rev) e.first).1
  refine ⟨⟨U,mem_sdiff.mpr ⟨j,h⟩,W,mem_sdiff.mpr ⟨k,g⟩,passage e⟩,?_⟩
  refine (law.2 v n).resolve_left ?_
  rintro ⟨A,o,u,m,a⟩
  have b := t.members (sub o)
  rcases e.cover _ (b.sub m) a.symm with l|l
  · exact h ((b.unique e.left m l) ▸ o)
  exact g ((b.unique e.right m l) ▸ o)

theorem bypass (t : Tree G S D C L) (crit : CriticalOn G S)
    (two : ∀ v ∈ Hh, degIn G Hh v ≤ 2)
    (j : P ∉ C) (m : U ∈ C) (e : Passage G S U P y) (r : Responsive G U y)
    (gain : Gained G S U L y) :
    ∃ B ⊂ C, U ∈ B ∧ Locked G S C B y ∧ MaximalAt G S C B y ∧
      ∃ v ∈ L, Inside G S (C \ B) v ∧ ¬G.Adj v y ∧
        (∃ x, Inside G S B x ∧ G.Adj x v) ∧
        ∃ w, LocalLaw G S B w ∧ w y ≠ 0 ∧ w v ≠ 0 := by
  obtain ⟨c,d,a,p,q,g,n,b,f⟩ := gain
  obtain ⟨B,k,u,⟨w,h,z⟩,lock,maxi⟩ := local_maximal crit two (fun _ => t.members) j e r m
  have sub : outside S B ⊆ S \ U := fun _ i =>
    mem_sdiff.mpr ⟨(out_iff.mp i).1,(out_iff.mp i).2 _ u⟩
  have hy := (mem_filter.mp e.port).1
  have i : y ∈ outside S B := out_iff.mpr ⟨(mem_sdiff.mp hy).1,
    fun _ o a => (mem_sdiff.mp hy).2 ((t.members (k o)).sub a)⟩
  obtain ⟨v,o,ne,nv,change⟩ := compensation h.1.1 (smaller p sub) (smaller q sub) i z n b
  have hv : v ∈ Hh := mem_sdiff.mpr ⟨(out_iff.mp o).1,fun a => nv (h.1.2 v a o)⟩
  have inside : v ∈ L := by_contra fun no => change (f _ hv no ne)
  have apart : ¬G.Adj v y := by
    intro adj
    have miss := g.valid _ hv _ hy adj
    rw [update_of_ne ne,update_self] at miss
    have off := q.valid _ (sub o) _ (sub i) adj
    rw [b] at off
    exact change (iff_of_false miss off)
  obtain ⟨far,near⟩ := far_link t two k lock h (smaller p sub) inside nv apart
  have strict : ¬ C ⊆ B := by
    obtain ⟨A,o,_⟩ := far
    exact fun rev => (mem_sdiff.mp o).2 (rev (mem_sdiff.mp o).1)
  exact ⟨B,⟨k,strict⟩,u,lock,maxi,v,inside,far,apart,near,w,h,z,nv⟩

#print axioms bypass
end ReturnTree
end ThreeEdges.Boundary
