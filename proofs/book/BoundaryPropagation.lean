import BoundaryEliminate

/-! # Conservation on the exterior of a family of low components -/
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
variable {C B : Finset (Finset V)}

def outside (S : Finset V) (C : Finset (Finset V)) := S \ C.biUnion id

omit [DecidableRel G.Adj] in
theorem lift (h : Conserved G (R.erase x) w) :
    Conserved G R (fun v => if v = x then 0 else w v) := by
  intro c d p q a k
  have r := h _ _ (smaller p (erase_subset ..)) (smaller q (erase_subset ..)) a k
  have trim (c : V → ℕ) : (∑ v ∈ R.erase x, if c v = a then w v else 0) =
      ∑ v ∈ R, if c v = a then (if v = x then 0 else w v) else 0 := by
    refine Eq.trans (sum_congr rfl (g := fun v => if c v = a then
      (if v = x then 0 else w v) else 0) (fun v i => by simp [(mem_erase.mp i).1])) ?_
    exact sum_subset (erase_subset ..) fun v j n => by
      have : v = x := by_contra fun b => n (mem_erase.mpr ⟨b,j⟩)
      simp [this]
  exact (trim c).symm.trans (r.trans (trim d))

def Signal (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (B : Finset (Finset V)) (y : V) :=
  ∃ w, Conserved G (outside S B) w ∧ (∀ v ∈ lo G S, v ∈ outside S B → w v = 0) ∧ w y ≠ 0

theorem start (crit : CriticalOn G S) (p : Component G Ll P) (r : Responsive G P y) :
    Signal G S {P} y := by
  obtain ⟨w,b,n⟩ := r
  have eq : outside S {P} = S \ P := by simp [outside]
  refine ⟨_,eq.symm ▸ exterior crit p.sub p.nonempty b,?_,n⟩
  intro v m rest
  rw [eq] at rest
  exact sum_eq_zero fun u j => ite_eq_right fun e => (mem_sdiff.mp rest).2 (p.closed _ j _ m e)

omit [DecidableRel G.Adj] in
theorem out_iff : v ∈ outside S B ↔ v ∈ S ∧ ∀ P ∈ B, v ∉ P := by
  simp [outside]

theorem still (p : Component G Ll P) (all : ∀ D ∈ B, Component G Ll D)
    (n : P ∉ B) : P ⊆ outside S B := by
  intro v i
  exact out_iff.mpr ⟨low_sub (p.sub i),fun D j k => n ((p.unique (all _ j) i k).symm ▸ j)⟩

theorem grow_support (h : Conserved G (outside S B) w)
    (z : ∀ v ∈ Ll, v ∈ outside S B → w v = 0) (all : ∀ D ∈ B, Component G Ll D)
    (two : ∀ v ∈ Hh, degIn G Hh v ≤ 2) (i : D ∈ B) (j : P ∉ B)
    (e : Passage G S D P x) (r : Responsive G P x)
    (skip : x ≠ y) (change : w y ≠ if G.Adj x y then w x else 0) (off : ∀ v ∈ P, ¬G.Adj v y) :
    ∃ f, Conserved G (outside S (insert P B)) f ∧
      (∀ v ∈ Ll, v ∈ outside S (insert P B) → f v = 0) ∧ f y ≠ 0 ∧
      ∀ v, w v = 0 → ¬G.Adj x v → (∀ t ∈ P, ¬G.Adj t v) → f v = 0 := by
  obtain ⟨u,b,l⟩ := r
  have a := (mem_filter.mp e.port).1
  have small : outside S B \ P ⊆ (S \ D) \ P := sdiff_subset_sdiff
    (fun _ m => mem_sdiff.mpr ⟨(out_iff.mp m).1,(out_iff.mp m).2 D i⟩) Subset.rfl
  have free : FreeAt G (outside S B \ P) x := by
    have fx := e.free two
    exact ⟨mem_sdiff.mpr ⟨out_iff.mpr ⟨(mem_sdiff.mp a).1,
      fun _ m k => (mem_sdiff.mp a).2 ((all _ m).sub k)⟩,(mem_sdiff.mp fx.1).2⟩,
      (degIn_mono small _).trans fx.2⟩
  have g := lift (eliminate free (show outside S B ⊆ S from sdiff_subset) e.right.sub
    (still e.right all j) e.right.nonempty h (fun _ k => z _ (e.right.sub k) (still e.right all j k)) b l)
  have eq : outside S (insert P B) = outside S B \ P := by
    ext v
    simp only [out_iff,mem_insert,mem_sdiff]
    grind
  rw [← eq] at g
  refine ⟨_,g,?_,?_,?_⟩
  case refine_3 =>
    intro v zv nv pv
    have zero : weight G P u v = 0 := sum_eq_zero fun t k => ite_eq_right (pv _ k)
    simp [combine,zv,nv,zero]
  · intro v m rest
    split
    · rfl
    next =>
      rw [eq] at rest
      have st := mem_sdiff.mp rest
      have nv : ¬G.Adj x v := fun adj => by
        rcases e.cover _ m adj with t|t
        · exact (out_iff.mp st.1).2 D i t
        exact st.2 t
      have zv : weight G P u v = 0 := sum_eq_zero fun t k =>
        ite_eq_right fun adj => st.2 (e.right.closed _ k _ m adj)
      simp [combine,z _ m st.1,nv,zv]
  have zy : weight G P u y = 0 := sum_eq_zero fun v m => ite_eq_right (off _ m)
  simp only [ite_eq_right skip.symm,combine,zy,mul_zero,add_zero]
  split_ifs at change ⊢ with adj
  · rw [mul_comm (w x),← mul_sub]
    exact mul_ne_zero l (sub_ne_zero.mpr change)
  rw [sub_zero]
  exact mul_ne_zero l change

theorem grow (h : Conserved G (outside S B) w)
    (z : ∀ v ∈ Ll, v ∈ outside S B → w v = 0) (all : ∀ D ∈ B, Component G Ll D)
    (two : ∀ v ∈ Hh, degIn G Hh v ≤ 2) (i : D ∈ B) (j : P ∉ B)
    (e : Passage G S D P x) (r : Responsive G P x)
    (skip : x ≠ y) (change : w y ≠ if G.Adj x y then w x else 0) (off : ∀ v ∈ P, ¬G.Adj v y) :
    Signal G S (insert P B) y := by
  obtain ⟨f,c,m,n,_⟩ := grow_support h z all two i j e r skip change off
  exact ⟨f,c,m,n⟩

end Projection
end ThreeEdges.Boundary
