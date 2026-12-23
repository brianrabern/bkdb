import Partition.WidePermission

/-! # A353 v2 VII §3. Index transport and constancy of the occupant-plus-completion set -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {p : Position V} {D I Q : Finset V} {l k n : Lift V} {x y : V}

structure FourIndex (G : SimpleGraph V) (l : Lift V) (I : Finset V) : Prop where
  sub : l.rows I ⊆ l.state.B
  four : G.IsNClique 4 (l.rows I)

omit [Fintype V] in
theorem image_swap_absent (out : x ∉ Q) (miss : y ∉ Q) :
    Q.image (Equiv.swap y x) = Q := by
  apply Eq.trans _ (image_id (s := Q))
  exact image_congr fun _ h => Equiv.swap_apply_of_ne_of_ne
    (fun e => miss (e ▸ h)) (fun e => out (e ▸ h))

omit [Fintype V] in
theorem image_swap_present (out : x ∉ Q) (hit : y ∈ Q) :
    Q.image (Equiv.swap y x) = (insert x Q).erase y := by
  have xy : x ≠ y := fun e => out (e.symm ▸ hit)
  have eq : (Q.erase y).image (Equiv.swap y x) = Q.erase y :=
    image_swap_absent (fun h => out (mem_erase.mp h).2) (notMem_erase _ _)
  calc
    _ = (insert y (Q.erase y)).image (Equiv.swap y x) := by rw [insert_erase hit]
    _ = _ := by rw [image_insert,eq,Equiv.swap_apply_left,erase_insert_of_ne xy]

theorem FourIndex.change (f : FourIndex G l I) (m : Reverse.Minimum G)
    (a : Initiate G p D l.state x y k.state) (eq : k.perm = l.perm.trans (Equiv.swap y x)) :
    (y ∉ l.rows I ∧ k.rows I = l.rows I) ∨
      (l.rows I = anchors G l.state.B x ∧ k.rows I = (insert x (l.rows I)).erase y) := by
  have w := a.wide m
  have e := w.effect m
  have out : x ∉ l.rows I := fun h =>
    disjoint_right.mp (a.source.stable m).primary.disj e.own (f.sub h)
  rw [Lift.rows_change eq]
  by_cases hit : y ∈ l.rows I
  · exact .inr ⟨w.four_eq m f.sub f.four (not_disjoint_iff.mpr ⟨_,hit,e.hit⟩),
      image_swap_present out hit⟩
  exact .inl ⟨hit,image_swap_absent out hit⟩

theorem FourIndex.step (f : FourIndex G l I) (m : Reverse.Minimum G)
    (a : Transit G p D l k) :
    FourIndex G k I ∧ support G (k.rows I) ⊆ support G (l.rows I) := by
  obtain ⟨x,y,act,eq⟩ := a
  have w := act.wide m
  rcases f.change m act eq with ⟨miss,same⟩ | ⟨hit,update⟩
  · refine ⟨⟨?_,same.symm ▸ f.four⟩,by rw [same]⟩
    rw [same,w.left]
    exact fun _ h => mem_erase.mpr ⟨fun e => miss (e ▸ h),mem_insert_of_mem (f.sub h)⟩
  obtain ⟨sub,four⟩ := f
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [update,w.left]
    exact erase_subset_erase _ (insert_subset_insert x sub)
  · rw [update,hit]
    exact ((w.four m).insert fun _ hv => (mem_anchors.mp hv).2).erase_of_mem
      (mem_insert_of_mem (w.effect m).hit)
  rw [update,hit]
  exact w.shrink m

theorem FourIndex.walk (f : FourIndex G l I) (m : Reverse.Minimum G)
    (path : ReflTransGen (Transit G p D) l k) :
    FourIndex G k I ∧ support G (k.rows I) ⊆ support G (l.rows I) := by
  induction path with
  | refl => exact ⟨f,Set.Subset.rfl⟩
  | tail _ step ih =>
    obtain ⟨next,sub⟩ := ih.1.step m step
    exact ⟨next,sub.trans ih.2⟩

theorem Stage.support_eq (g : Stage G p D l) (m : Reverse.Minimum G)
    (f : FourIndex G l I) (path : ReflTransGen (Transit G p D) l k) :
    support G (k.rows I) = support G (l.rows I) := by
  obtain ⟨next,sub⟩ := f.walk m path
  exact Set.Subset.antisymm sub (next.walk m (g.terminal _ path)).2

end BK9.V3.Partition
