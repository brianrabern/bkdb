import BoundaryCircuit

/-! # Reading a return from the graph of low components -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V T : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D H S L : Finset V} {x y : V} {w : V → ℤ} {a : ℕ}  {P R : Finset V} {z r : V}


/-- Start at D and traverse links backwards. At a step from Q to P
the high v must respond at P. Of the high ports of D only y can be
used. No simplicity or disjointness assumption on the walk is needed. -/
inductive Trace (G : SimpleGraph V) [DecidableRel G.Adj] (S D : Finset V) (y : V) :
    Finset V → Prop
  | start : Trace G S D y D
  | step {Q P : Finset V} {v : V} : Trace G S D y Q → Component G (lo G S) P →
      v ∈ hi G S → (v = y ∨ ¬∃ i ∈ D, G.Adj i v) →
      degIn G (S \ (Q ∪ P)) v ≤ 2 → Responsive G P v → Trace G S D y P

def Back (G : SimpleGraph V) [DecidableRel G.Adj] (S D : Finset V) (x y : V) :=
  ∀ r ∈ lo G S, G.Adj x r → ∃ P, Trace G S D y P ∧ r ∈ P

def Keep (G : SimpleGraph V) (S D : Finset V) (y : V) (R : Finset V) :=
  ∀ v ∈ S \ D, v ≠ y → (∃ i ∈ D, G.Adj i v) → v ∈ R

structure Reduced (G : SimpleGraph V) [DecidableRel G.Adj] (S D : Finset V)
    (y : V) (R : Finset V) : Prop where
  strip : Strip G S D R
  keep : Keep G S D y R
  least : ∀ U, Strip G S D U → Keep G S D y U → R.card ≤ U.card

theorem reduce (G : SimpleGraph V) [DecidableRel G.Adj] (S D : Finset V) (y : V) :
    ∃ R, Reduced G S D y R := by
  let A := (S \ D).powerset.filter fun U => Strip G S D U ∧ Keep G S D y U
  obtain ⟨R,i,t⟩ := exists_min_image A Finset.card
    ⟨S \ D,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,.start,fun _ h _ _ => h⟩⟩
  obtain ⟨_,s,k⟩ := mem_filter.mp i
  exact ⟨R,s,k,fun U l h => t U (mem_filter.mpr ⟨mem_powerset.mpr l.restores.sub,l,h⟩)⟩

namespace Reduced
variable (t : Reduced G S D y R) (d : Component G (lo G S) D)
include d

theorem kept (i : x ∈ S \ D) (hit : ∃ v ∈ D, G.Adj v x) : x ∉ lo G S := by
  obtain ⟨v,j,e⟩ := hit
  exact fun l => (mem_sdiff.mp i).2 (d.closed _ j _ l e)

include t
theorem closed (i : x ∈ R) (l : x ∈ lo G S) (j : z ∈ S) (e : G.Adj x z) : z ∈ R := by
  by_contra n
  have sub : R ⊆ S.erase z := fun u h => mem_erase.mpr
    ⟨by rintro rfl; contradiction,(mem_sdiff.mp (t.strip.restores.sub h)).1⟩
  have le := degIn_mono (G := G) sub x
  have a := degIn_erase_lt j e
  have g := (mem_filter.mp l).2
  apply (card_erase_lt_of_mem i).not_ge
  refine t.least _ (.drop t.strip i (by omega)) (fun u h b r =>
    mem_erase.mpr ⟨?_,t.keep u h b r⟩)
  rintro rfl
  exact kept d h r l

theorem whole (p : Component G (lo G S) P) (i : x ∈ R) (m : x ∈ P) : P ⊆ R := by
  have along (v) (r : Reach G P x v) : v ∈ R := by
    induction r with
    | refl => exact i
    | tail path e h =>
      exact t.closed d h (p.sub (Reach.mem path m)) (low_sub (p.sub e.2)) e.1
  exact fun v h => along _ (p.conn x m v h)

theorem gone (a : Trace G S D y P) : Disjoint R P := by
  induction a with
  | start => exact Finset.disjoint_left.mpr fun _ h => (mem_sdiff.mp (t.strip.restores.sub h)).2
  | @step Q P v _ p i b k m ih =>
    apply Finset.disjoint_left.mpr
    intro u h j
    have sub := t.whole d p h j
    obtain ⟨w,_,n⟩ := id m
    have hit : ∃ z ∈ P, G.Adj z v := by
      by_contra! no
      exact n (sum_eq_zero fun _ r => ite_eq_right (no _ r))
    obtain ⟨z,l,e⟩ := hit
    have vr := t.closed d (sub l) (p.sub l) (mem_sdiff.mp i).1 e
    have rs := t.strip.restores.sub.trans (sdiff_subset (s := S) (t := D))
    have small : R \ P ⊆ S \ (Q ∪ P) := by
      intro w o
      obtain ⟨r,f⟩ := mem_sdiff.mp o
      exact mem_sdiff.mpr ⟨rs r,fun a => Finset.disjoint_left.mp ih r ((mem_union.mp a).resolve_right f)⟩
    have free : FreeAt G (R \ P) v :=
      ⟨mem_sdiff.mpr ⟨vr,fun g => (mem_sdiff.mp i).2 (p.sub g)⟩,(degIn_mono small _).trans k⟩
    have lt := (card_erase_lt_of_mem free.1).trans_le (card_le_card sdiff_subset)
    apply lt.not_ge
    refine t.least _ (.step t.strip sub p.sub p.nonempty free m) (fun r a f o =>
      mem_erase.mpr ⟨?_,mem_sdiff.mpr ⟨t.keep _ a f o,fun g => kept d a o (p.sub g)⟩⟩)
    rintro rfl
    exact b.elim f (fun q => q o)

end Reduced

theorem Back.via (h : Back G S D x y) (d : Component G (lo G S) D)
    (i : x ∈ ports G (hi G S) D) (n : x ≠ y) : ReturnVia G S D x y := by
  obtain ⟨R,t⟩ := reduce G S D y
  obtain ⟨j,k⟩ := mem_filter.mp i
  obtain ⟨v,l,e⟩ := degIn_pos_iff.mp k
  have m : x ∈ S \ D := mem_sdiff.mpr ⟨(mem_sdiff.mp j).1,fun a => (mem_sdiff.mp j).2 (d.sub a)⟩
  refine ⟨R,t.strip,t.keep x m n ⟨v,l,e.symm⟩,fun r a b => ?_,t.keep⟩
  refine mem_sdiff.mpr ⟨(mem_sdiff.mp (t.strip.restores.sub a)).1,fun q => ?_⟩
  obtain ⟨P,f,g⟩ := h r q b
  exact Finset.disjoint_left.mp (t.gone d f) a g

end ThreeEdges.Boundary
