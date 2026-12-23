import HighPartition

/-! # A low in two marked triangles has already spent all four contacts -/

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

structure Marking (F : SimpleGraph V) [DecidableRel F.Adj] (X Z B : Finset V)
    (tri : V → Finset V) : Prop where
  marked : Z ⊆ tops F X
  data : ∀ z ∈ Z, tri z ⊆ lowsOf F X ∧ tri z ⊆ B ∧ F.IsNClique 3 (tri z) ∧
    ∀ v ∈ tri z, F.Adj z v

namespace Marking
variable {tri : V → Finset V}

def owners (Z : Finset V) (tri : V → Finset V) (T : Finset V) := Z.filter (tri · = T)
def layer (Z : Finset V) (tri : V → Finset V) (n : ℕ) :=
  (Z.image tri).filter fun T => (owners Z tri T).card = n

variable (d : Marking F X Z B tri)
include d

theorem budget (hv : v ∈ lowsOf F X) :
    degIn F (lowsOf F X) v + degIn F Z v ≤ 4 := by
  have dis : Disjoint (lowsOf F X) Z := disjoint_sdiff.mono_right d.marked
  have sub : lowsOf F X ∪ Z ⊆ X :=
    union_subset (filter_subset _ _) (d.marked.trans sdiff_subset)
  rw [← degIn_union dis,← (mem_filter.mp hv).2]
  exact card_le_card fun _ k =>
    mem_anchors.mpr ⟨sub (mem_anchors.mp k).1,(mem_anchors.mp k).2⟩

theorem inside (hz : z ∈ Z) (hv : v ∈ tri z) :
    (tri z).erase v ⊆ anchors F (lowsOf F X) v ∧ 2 ≤ degIn F (lowsOf F X) v := by
  obtain ⟨sub,_,⟨cl,three⟩,_⟩ := d.data _ hz
  have le : (tri z).erase v ⊆ anchors F (lowsOf F X) v := by
    intro u hu
    obtain ⟨ne,k⟩ := mem_erase.mp hu
    exact mem_anchors.mpr ⟨sub k,cl hv k ne.symm⟩
  exact ⟨le,by simpa [degIn,card_erase_of_mem hv,three] using card_le_card le⟩

theorem apart (hz : z ∈ Z) (hw : w ∈ Z) (ne : z ≠ w)
    (hv : v ∈ tri z) (hv' : v ∈ tri w) :
    (tri z).erase v = anchors F (lowsOf F X) v := by
  have sub : ({z,w} : Finset V) ⊆ anchors F Z v := by
    rw [insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_anchors.mpr ⟨hz,((d.data _ hz).2.2.2 _ hv).symm⟩,
      mem_anchors.mpr ⟨hw,((d.data _ hw).2.2.2 _ hv').symm⟩⟩
  have two : 2 ≤ degIn F Z v := by simpa [degIn,ne] using card_le_card sub
  have bound := d.budget ((d.data _ hz).1 hv)
  apply eq_of_subset_of_card_le (d.inside hz hv).1
  rw [card_erase_of_mem hv,(d.data _ hz).2.2.1.2]
  change degIn F (lowsOf F X) v ≤ _
  omega

theorem separate : (↑(Z.image tri) : Set (Finset V)).PairwiseDisjoint id := by
  intro T ht U hu ne
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
  apply Finset.disjoint_left.mpr
  intro v hv hv'
  have diff : z ≠ w := fun eq => ne (congrArg tri eq)
  have eq := (d.apart hz hw diff hv hv').trans (d.apart hw hz diff.symm hv' hv).symm
  exact ne (by simpa [insert_erase (show v ∈ tri z from hv),
    insert_erase (show v ∈ tri w from hv')] using congrArg (insert v) eq)

theorem contacts (hv : v ∈ T) : (owners Z tri T).card ≤ degIn F Z v := by
  apply card_le_card
  intro z hz
  obtain ⟨k,rfl⟩ := mem_filter.mp hz
  exact mem_anchors.mpr ⟨k,((d.data _ k).2.2.2 _ hv).symm⟩

theorem layers : layer Z tri 1 ∪ layer Z tri 2 = Z.image tri := by
  apply Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _))
  intro T h
  obtain ⟨z,hz,rfl⟩ := mem_image.mp h
  have three := (d.data _ hz).2.2.1.2
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (tri z).card by omega)
  have pos : 0 < (owners Z tri (tri z)).card := card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,rfl⟩⟩
  have := d.budget ((d.data _ hz).1 hv)
  have := (d.inside hz hv).2
  have := d.contacts hv
  simp only [mem_union,mem_filter,h,true_and]
  omega

theorem count : (layer Z tri 1).card + 2 * (layer Z tri 2).card = Z.card := by
  have eq : (Z.image tri).biUnion (owners Z tri) = Z := by
    ext z
    simp [owners]
    grind
  have dis : (↑(Z.image tri) : Set (Finset V)).PairwiseDisjoint (owners Z tri) := by
    intro T _ U _ ne
    exact disjoint_left.mpr fun _ h k => ne ((mem_filter.mp h).2.symm.trans (mem_filter.mp k).2)
  have sep : Disjoint (layer Z tri 1) (layer Z tri 2) := by
    exact disjoint_left.mpr fun _ h k => absurd
      ((mem_filter.mp h).2.symm.trans (mem_filter.mp k).2) (by decide)
  have sum (n : ℕ) : ∑ T ∈ layer Z tri n, (owners Z tri T).card = (layer Z tri n).card * n := by
    rw [sum_congr rfl (show ∀ T ∈ layer Z tri n, (owners Z tri T).card = n from
      fun _ k => (mem_filter.mp k).2)]
    simp
  have c := (card_biUnion dis).symm.trans (congrArg Finset.card eq)
  rw [← d.layers,sum_union sep,sum,sum,mul_one,mul_comm _ 2] at c
  exact c

theorem across : Disjoint ((layer Z tri 1).biUnion id) ((layer Z tri 2).biUnion id) := by
  apply Finset.disjoint_left.mpr
  intro v hv hv'
  obtain ⟨T,ht,k⟩ := mem_biUnion.mp hv
  obtain ⟨U,hu,l⟩ := mem_biUnion.mp hv'
  have ne : T ≠ U := by
    rintro rfl
    exact absurd ((mem_filter.mp ht).2.symm.trans (mem_filter.mp hu).2) (by decide)
  exact disjoint_left.mp (d.separate (mem_filter.mp ht).1 (mem_filter.mp hu).1 ne) k l

end Marking
end ThreeEdges.Support.Policy
