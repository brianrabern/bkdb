import Partition.TransferTest

/-! # A353 v2 VI §4. Fives through an independent tip and a member of its core -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {u b y z : V} {F A : Finset V}

/-- An exterior row seeing a tip and at least three display rows would
extend the core and the tip to a seven. -/
theorem small_tip_cap (m : Reverse.Minimum G) (d : Tips.Display G F b y)
    (size : F.card = 5) (small : ¬ Large G b)
    (out : z ∈ Tips.exterior F b y) (hit : u ∈ F) (zu : G.Adj z u) (zb : G.Adj z b) :
    degIn G (F ∪ {b,y}) z ≤ 2 := by
  by_cases full : Completes G F z
  · have five : G.IsNClique 5 F := ⟨fun _ i _ j => d.clique _ i _ j,size⟩
    have seven := (five.insert d.left).insert (a := z) (by
      intro v hv
      rcases mem_insert.mp hv with rfl | vf
      · exact zb
      exact full _ vf)
    exact (small ⟨_,seven,mem_insert_of_mem (mem_insert_self _ _)⟩).elim
  unfold Completes at full
  push Not at full
  obtain ⟨v,vf,miss⟩ := full
  exact d.partial_contacts m.childMinimal out hit vf zu.symm (fun e => miss e.symm)

/-- At intersection two or three, the other tip contradicts the exterior
degree bound for a five meeting a six. Larger intersections are forced to
stay inside the six by the partial-contact bound. -/
theorem tip_five (m : Reverse.Minimum G) (d : Tips.Display G F b y)
    (size : F.card = 5) (small : ¬ Large G b)
    (five : G.IsNClique 5 A) (ba : b ∈ A) (uf : u ∈ F) (ua : u ∈ A) :
    A ⊆ insert b F := by
  have core : G.IsNClique 5 F := ⟨fun _ i _ j => d.clique _ i _ j,size⟩
  have six := core.insert d.left
  have low : 2 ≤ (A ∩ insert b F).card := one_lt_card.mpr
    ⟨b,mem_inter.mpr ⟨ba,mem_insert_self _ _⟩,u,mem_inter.mpr ⟨ua,mem_insert_of_mem uf⟩,
      (d.left _ uf).ne⟩
  have no : ¬ Tips.HasSeven G (A ∪ insert b F) := by
    rintro ⟨K,inc,seven⟩
    have hit : ¬ Disjoint K A := by
      intro dis
      have sub : K ⊆ insert b F := fun _ hv =>
        (mem_union.mp (inc hv)).resolve_left (disjoint_left.mp dis hv)
      have le := card_le_card sub
      rw [seven.card_eq,six.card_eq] at le
      contradiction
    obtain ⟨v,vk,va⟩ := not_disjoint_iff.mp hit
    exact small (Large.five ⟨_,seven,vk⟩ m five va ba)
  have many : 4 ≤ (A ∩ insert b F).card := by
    by_contra! few
    have out : y ∉ insert b F := by simp [d.ne.symm,d.out.2]
    have le := wing_three m five six low (by omega) no out
    have bound : F.card ≤ degIn G (insert b F) y :=
      card_le_card fun _ h => mem_anchors.mpr ⟨mem_insert_of_mem h,d.right _ h⟩
    omega
  intro z za
  by_contra out
  have zb := five.isClique za ba (fun e => out (e.symm ▸ mem_insert_self _ _))
  have zu := five.isClique za ua (fun e => out (e.symm ▸ mem_insert_of_mem uf))
  have zy : z ≠ y := fun e => d.nonedge (e ▸ zb.symm)
  have ext : z ∈ Tips.exterior F b y := by
    simp [Tips.exterior,zy,zb.ne,show z ∉ F from fun h => out (mem_insert_of_mem h)]
  have cap := small_tip_cap m d size small ext uf zu zb
  have inc : insert b F ⊆ F ∪ {b,y} := insert_subset (by simp) subset_union_left
  have le : (A ∩ insert b F).card ≤ degIn G (F ∪ {b,y}) z := card_le_card fun _ h =>
    mem_anchors.mpr ⟨inc (mem_inter.mp h).2,
      five.isClique za (mem_inter.mp h).1 (fun e => out (e.symm ▸ (mem_inter.mp h).2))⟩
  omega

end BK9.V3.Partition
