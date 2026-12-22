import DirectFour

/-! # XIV §1. One display, a repeated colour, and the two exterior palettes. -/
namespace BK9.V3.Direct
open Finset Reverse MuleLists MuleLemmas Tips

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {A R : Finset V}
    {q y s v : V} {c : V → ℕ}

/-- A is the fixed low triangle. B denotes only the opposite wing.
The exterior pairs are given individually, including for a centre of size three. -/
structure Frame (G : SimpleGraph V) (A : Finset V) (q y : V) where
  T : Finset V
  B : Finset V
  w : V
  E : V → Finset V
  centre : Centre G T (A ∪ B) E
  upper : T.card ≤ 3
  triangle : G.IsNClique 3 A
  five : G.IsNClique 5 (T ∪ B)
  separate : Disjoint A B
  tip : q ∈ T
  other : w ∈ T
  ne : q ≠ w
  yout : y ∉ T ∪ (A ∪ B)
  touch : ∀ a ∈ A, G.Adj y a
  ext : ∀ x ∈ T, ∀ a ∈ E x, G.Adj x a ∧ a ∉ insert y (T ∪ (A ∪ B))
  pair : ∀ x ∈ T, (E x).card = 2
  cross : ∀ b ∈ B, ∃ a ∈ A, ¬ G.Adj a b

namespace Frame
variable (f : Frame G A q y)

def block := insert y (f.T ∪ (A ∪ f.B))
def base [Fintype V] := univ \ f.block
def test [Fintype V] (s v : V) := f.base ∪ {s,v}

include f
theorem apart : Disjoint f.T (A ∪ f.B) :=
  disjoint_left.mpr (fun _ h k => (f.centre.full _ h _ k).ne rfl)

theorem yA : y ∉ A := fun h => f.yout (mem_union_right _ (mem_union_left _ h))
theorem yB : y ∉ f.B := fun h => f.yout (mem_union_right _ (mem_union_right _ h))
theorem yT : y ∉ f.T := fun h => f.yout (mem_union_left _ h)

theorem basic : ∃ a ∈ A, ∃ b ∈ f.B, ¬ G.Adj a b := by
  have neq : f.B.Nonempty := by
    by_contra e
    have := f.five.card_eq
    rw [not_nonempty_iff_eq_empty.mp e,union_empty] at this
    have := f.upper
    omega
  obtain ⟨b,hb⟩ := neq
  obtain ⟨a,ha,k⟩ := f.cross b hb
  exact ⟨a,ha,b,hb,k⟩

variable [Fintype V]

theorem ext_base {x a : V} (hx : x ∈ f.T) (ha : a ∈ f.E x) : a ∈ f.base :=
  mem_sdiff.mpr ⟨mem_univ _,(f.ext _ hx _ ha).2⟩

theorem dis_base : Disjoint f.T f.base :=
  disjoint_left.mpr fun _ i j => (mem_sdiff.mp j).2 (mem_insert_of_mem (mem_union_left _ i))

theorem dis_wing : Disjoint (A ∪ f.B) f.base :=
  disjoint_left.mpr fun _ i j => (mem_sdiff.mp j).2 (mem_insert_of_mem (mem_union_right _ i))

theorem off_y : y ∉ f.base := fun i => (mem_sdiff.mp i).2 (mem_insert_self ..)

theorem keep (hs : s ∈ A) (hv : v ∈ f.B) :
    Disjoint f.T (f.test s v) ∧ (∀ a ∈ A, a ≠ s → a ∉ f.test s v) := by
  have hj := f.apart
  constructor
  · exact disjoint_union_right.mpr ⟨f.dis_base,hj.mono_right
      (insert_subset (mem_union_left _ hs) (singleton_subset_iff.mpr (mem_union_right _ hv)))⟩
  · intro a i ne h
    rcases mem_union.mp h with j | j
    · exact disjoint_left.mp f.dis_wing (mem_union_left _ i) j
    · exact disjoint_left.mp f.separate i (mem_singleton.mp
        ((mem_insert.mp j).resolve_left ne) ▸ hv)

variable [DecidableRel G.Adj]

theorem left_cost (m : Minimum G) (hs : s ∈ A) (h : R ⊆ f.base) : degIn G R s ≤ 4 := by
  let X := insert y (f.T ∪ A.erase s)
  have n : 5 ≤ X.card := by
    have yout : y ∉ f.T ∪ A.erase s := fun i =>
      (mem_union.mp i).elim f.yT (fun e => f.yA (mem_erase.mp e).2)
    have d : Disjoint f.T (A.erase s) := f.apart.mono_right
      ((erase_subset ..).trans subset_union_left)
    unfold X
    rw [card_insert_of_notMem yout,card_union_of_disjoint d,
      card_erase_of_mem hs,f.triangle.card_eq]
    have := f.centre.size
    omega
  have sub : X ⊆ f.block := insert_subset_insert y (union_subset_union (Subset.refl _)
    ((erase_subset ..).trans subset_union_left))
  have cost := deleted_neighbors (G := G) (z := s) (A := X) (S := R) m
    (fun _ i => mem_sdiff.mpr ⟨mem_univ _,fun k => (mem_sdiff.mp (h i)).2 (sub k)⟩) (by
      intro a i
      rcases mem_insert.mp i with rfl | j
      · exact (f.touch _ hs).symm
      rcases mem_union.mp j with k | k
      · exact (f.centre.full _ k _ (mem_union_left _ hs)).symm
      · exact f.triangle.isClique hs (mem_erase.mp k).2 (mem_erase.mp k).1.symm)
  omega

theorem right_cost (m : Minimum G) (hv : v ∈ f.B) (h : R ⊆ f.base) : degIn G R v ≤ 5 := by
  have vb : v ∈ f.T ∪ f.B := mem_union_right _ hv
  have sub : f.T ∪ f.B ⊆ f.block := (union_subset_union (Subset.refl _)
    subset_union_right).trans (subset_insert ..)
  have cost := deleted_neighbors (G := G) (z := v) (A := (f.T ∪ f.B).erase v) (S := R) m
    (fun _ i => mem_sdiff.mpr ⟨mem_univ _,fun k =>
      (mem_sdiff.mp (h i)).2 (sub (mem_erase.mp k).2)⟩)
    (fun _ j => f.five.isClique vb (mem_erase.mp j).2 (mem_erase.mp j).1.symm)
  rw [card_erase_of_mem vb,f.five.card_eq] at cost
  omega

omit [Fintype V] [DecidableRel G.Adj] in
theorem two_blank (hs : s ∈ A) (h : ∀ a ∈ A, a ≠ s → a ∉ R) :
    ∃ a ∉ R, ∃ b ∉ R, a ≠ b ∧ G.Adj y a ∧ G.Adj y b := by
  obtain ⟨a,i,b,j,ne⟩ := one_lt_card.mp
    (show 1 < (A.erase s).card by rw [card_erase_of_mem hs,f.triangle.card_eq]; decide)
  obtain ⟨as',ha⟩ := mem_erase.mp i
  obtain ⟨bs,hb⟩ := mem_erase.mp j
  exact ⟨a,h _ ha as',b,h _ hb bs,ne,f.touch _ ha,f.touch _ hb⟩

theorem palette (m : Minimum G) (hs : s ∈ A) (hv : v ∈ f.B)
    (hc : Good G c (f.test s v)) (eq : c s = c v) :
    (f.E f.w).image c = (f.E q).image c ∧ ((f.E q).image c).card = 2 := by
  obtain ⟨dis,h⟩ := f.keep hs hv
  obtain ⟨a,ha,b,hb,ne,ea,eb⟩ := f.two_blank hs h
  obtain ⟨d,old,good⟩ := restore_one m hc ha hb ne ea eb
  have dj := disjoint_insert_right.mpr ⟨f.yT,dis⟩
  obtain ⟨g,fix,ok⟩ := f.centre.wings m good dj
  have rep : ((A ∪ f.B).image g).card < (A ∪ f.B).card := by
    have agree (u) (i : u ∈ f.test s v) : g u = c u :=
      (fix _ (mem_insert_of_mem i)).trans (old _ i)
    apply lt_of_le_of_ne card_image_le
    intro e
    have sv := card_image_iff.mp e (mem_union_left _ hs) (mem_union_right _ hv)
      (by rw [agree s (by simp [test]),agree v (by simp [test]),eq])
    exact disjoint_left.mp f.separate hs (sv.symm ▸ hv)
  have fail : ¬ Extends G g (insert y (f.test s v) ∪ (A ∪ f.B)) f.T := by
    rintro ⟨t,_,tgood⟩
    apply no_good m.childMinimal
    apply tgood.mono
    intro u i
    by_cases j : u ∈ f.block
    · rcases mem_insert.mp j with rfl | j
      · exact mem_union_left _ (mem_union_left _ (mem_insert_self ..))
      rcases mem_union.mp j with j | j
      · exact mem_union_right _ j
      · exact mem_union_left _ (mem_union_right _ j)
    exact mem_union_left _ (mem_union_left _ (mem_insert_of_mem
      (mem_union_left _ (mem_sdiff.mpr ⟨i,j⟩))))
  have force := f.centre.failure ok (disjoint_union_right.mpr ⟨dj,f.apart⟩) rep fail
  have keep (x) (hx : x ∈ f.T) : (f.E x).image g = (f.E x).image c :=
    image_congr (fun _ i => by
      have j : _ ∈ f.test s v := mem_union_left _ (f.ext_base hx i)
      exact (fix _ (mem_insert_of_mem j)).trans (old _ j))
  rw [← keep _ f.other,← keep _ f.tip]
  exact ⟨force.equal _ f.other _ f.tip,force.two _ f.tip⟩

end Frame
end BK9.V3.Direct
