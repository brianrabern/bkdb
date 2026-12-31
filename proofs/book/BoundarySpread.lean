import BoundaryIncoming

/-! # A change at two vertices cannot spread to a larger block -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S L P Q R : Finset V} {x y z : V}
local notation "Hh" => hi G S
local notation "Ll" => lo G S

variable {A B U : Finset V} {v : V} {w : V → ℤ}
    {M N : V → Finset ℕ} {a b : ℕ}

noncomputable def deltaAt (U : Finset V) (M N : V → Finset ℕ) (b : ℕ) :=
  U.filter fun x => ¬(b ∈ M x ↔ b ∈ N x)

theorem pin_one (t : Balanced G w U) (m : Bad G U M) (n : Bad G U N)
    (i : v ∈ U) (h : ∀ x ∈ U, x ≠ v → (b ∈ M x ↔ b ∈ N x)) :
    b ∈ M v ↔ b ∈ N v := by
  have e := pin t b b m n v i (fun x j k => by simp only [pop,h x j k])
  unfold pop at e
  split_ifs at e <;> simp_all only [iff_self]

theorem split_one (p : SplitAt G U A B v) (cn : ConnOn G U) (m : Bad G U M)
    (b : ℕ) : b ∈ restrictAt G A M v v ↔ b ∈ M v ∧ b ∉ restrictAt G B M v v := by
  have h : b ∈ blocked G A M v → b ∉ blocked G B M v := fun i => Finset.disjoint_left.mp (exactSplit p cn m.1 m.2).1 i
  simp only [restrictAt,update_self,← partition p m.2,mem_union]
  tauto

theorem thin_side (p : SplitAt G U A B v) (cn : ConnOn G U)
    (m : Bad G U M) (n : Bad G U N) :
    (deltaAt A (restrictAt G A M v) (restrictAt G A N v) b).card ≤
      (deltaAt U M N b).card := by
  let X := deltaAt A (restrictAt G A M v) (restrictAt G A N v) b
  let Y := deltaAt U M N b
  have sub : X.erase v ⊆ Y := by
    intro x h
    obtain ⟨d,i⟩ := mem_erase.mp h
    obtain ⟨j,e⟩ := mem_filter.mp i
    exact mem_filter.mpr ⟨p.sub j,by simpa only [restrictAt,update_of_ne d] using e⟩
  change X.card ≤ Y.card
  by_cases i : v ∈ X
  · by_contra! h
    have eq := eq_of_subset_of_card_le sub (by rw [card_erase_of_mem i]; omega)
    have f (x) (j : x ∈ B) : b ∈ M x ↔ b ∈ N x := by
      by_contra k
      have r : x ∈ Y := mem_filter.mpr ⟨p.rev.sub j,k⟩
      rw [← eq] at r
      obtain ⟨z,l⟩ := mem_erase.mp r
      have a := mem_inter.mpr ⟨(mem_filter.mp l).1,j⟩
      rw [p.meet,mem_singleton] at a
      exact z a
    have g := pin_one (decompose (p.rev.conn cn) ⟨_,p.rev.mem⟩)
      (m.side p.rev cn) (n.side p.rev cn) p.rev.mem (b := b)
      (fun x j d => by simpa only [restrictAt,update_of_ne d] using f x j)
    apply (mem_filter.mp i).2
    rw [split_one p cn m,split_one p cn n,g,f v p.rev.mem]
  rw [erase_eq_of_notMem i] at sub
  exact card_le_card sub

end ThreeEdges.Boundary
