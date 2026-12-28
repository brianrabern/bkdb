import OreResidue

/-! # Counting the remaining highs by removing isolated vertices and reserved pairs -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

variable {A B L U : Finset V} {a c : V} {F : SimpleGraph V} [DecidableRel F.Adj]

variable {H I Z : Finset V}

noncomputable abbrev lowsOf (F : SimpleGraph V) [DecidableRel F.Adj] (X : Finset V) :=
  lowPart F 4 X
noncomputable abbrev tops (F : SimpleGraph V) [DecidableRel F.Adj] (X : Finset V) :=
  X \ lowsOf F X

def Fork (F : SimpleGraph V) [DecidableRel F.Adj] (X : Finset V) :=
  ∃ x ∈ tops F X, ∃ y ∈ tops F X, ∃ z ∈ tops F X, y ≠ z ∧ F.Adj x y ∧ F.Adj x z

structure HighPartition (F : SimpleGraph V) (H A I Z : Finset V) : Prop where
  active : A ⊆ H
  marked : Z ⊆ H
  other : I = H \ (A ∪ Z)
  disj : Disjoint A Z
  closed : ∀ x ∈ A, ∀ y ∈ H, F.Adj x y → y ∈ A
  pairs : ∀ x ∈ Z, ∃ y ∈ I, F.Adj x y ∧ ∀ v ∈ H, F.Adj x v → v = y
  rest : ∀ x ∈ I, ∀ y ∈ H, F.Adj x y → y ∈ Z ∧ ∀ v ∈ H, F.Adj x v → v = y

namespace HighPartition
variable (d : HighPartition F H A I Z)
include d

omit [DecidableRel F.Adj] in
theorem base : I ⊆ H := d.other ▸ sdiff_subset

omit [DecidableRel F.Adj] in
theorem distinct : Disjoint A I := by
  rw [d.other]
  exact disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 (mem_union_left _ h)

omit [DecidableRel F.Adj] in
theorem designated : H \ (A ∪ I) = Z := by
  rw [d.other]
  ext x
  have az : x ∈ A → x ∉ Z := fun h => disjoint_left.mp d.disj h
  have zh := @d.marked x
  simp only [mem_union,mem_sdiff]
  tauto

omit [DecidableRel F.Adj] in
theorem size : H.card = A.card + Z.card + I.card := by
  have sub := union_subset d.active d.marked
  rw [d.other,card_sdiff_of_subset sub,← card_union_of_disjoint d.disj]
  exact (Nat.add_sub_of_le (card_le_card sub)).symm

omit [DecidableRel F.Adj] in
theorem stable (hx : x ∈ I) (hy : y ∈ I) (e : F.Adj x y) : False := by
  have yz := (d.rest _ hx _ (d.base hy) e).1
  rw [d.other] at hy
  exact (mem_sdiff.mp hy).2 (mem_union_right _ yz)

variable (split : ∀ x ∈ H, degIn F L x + degIn F H x = 5)
include split
theorem partners [Nonempty V] : ∃ R ⊆ I, R.card = Z.card ∧ ∀ x ∈ I,
    5 ≤ degIn F L x + if x ∈ R then 1 else 0 := by
  classical
  choose! mate inside adj only using d.pairs
  refine ⟨Z.image mate,?_,card_image_of_injOn ?_,?_⟩
  · exact image_subset_iff.mpr inside
  · intro a ha b hb eq
    have e : F.Adj (mate a) b := eq.symm ▸ (adj b hb).symm
    exact ((d.rest _ (inside a ha) _ (d.marked ha) (adj a ha).symm).2 b (d.marked hb) e).symm
  intro x hx
  have deg := split x (d.base hx)
  have one : degIn F H x ≤ 1 := by
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨yh,xy⟩ := mem_anchors.mp hy
    obtain ⟨zh,xz⟩ := mem_anchors.mp hz
    exact ((d.rest _ hx _ yh xy).2 _ zh xz).symm
  split
  · omega
  next no =>
    have zero : degIn F H x = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨yh,xy⟩ := mem_anchors.mp hy
      have yz := (d.rest _ hx _ yh xy).1
      exact no (mem_image.mpr ⟨y,yz,(only _ yz _ (d.base hx) xy.symm).symm⟩)
    omega

theorem triple (size : A.card = 3) (hx : x ∈ A) :
    (∀ y ∈ I, ¬ F.Adj x y) ∧ 3 ≤ degIn F L x := by
  refine ⟨fun _ hy e => disjoint_left.mp d.distinct (d.closed _ hx _ (d.base hy) e) hy,?_⟩
  have sub : anchors F H x ⊆ A.erase x := by
    intro y hy
    obtain ⟨yh,xy⟩ := mem_anchors.mp hy
    exact mem_erase.mpr ⟨xy.ne.symm,d.closed _ hx y yh xy⟩
  have bound : degIn F H x ≤ (A.erase x).card := card_le_card sub
  rw [card_erase_of_mem hx,size] at bound
  have := split x (d.active hx)
  omega

omit split d in
theorem large (p : HighPartition F (tops F X) A I Z) (fork : Fork F X) : 3 ≤ A.card := by
  obtain ⟨x,hx,y,hy,z,hz,ne,xy,xz⟩ := fork
  have xa : x ∈ A := by
    by_contra no
    by_cases mark : x ∈ Z
    · obtain ⟨v,_,_,only⟩ := p.pairs x mark
      exact ne ((only y hy xy).trans (only z hz xz).symm)
    have xi : x ∈ I := p.other.symm ▸ mem_sdiff.mpr ⟨hx,by simp [no,mark]⟩
    exact ne ((p.rest _ xi _ hy xy).2 z hz xz).symm
  have sub : ({x,y,z} : Finset V) ⊆ A := by
    simp [insert_subset_iff,xa,p.closed _ xa _ hy xy,p.closed _ xa _ hz xz]
  simpa [xy.ne,xz.ne,ne] using card_le_card sub

end HighPartition
end ThreeEdges.Support.Policy
