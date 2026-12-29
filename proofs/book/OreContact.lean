import HighClusters

/-! # Low vertices in Ore compositions of maximum degree five

Both tips of a join become high. All earlier highs survive. This
observation needs neither a restriction on the highs nor density.
-/
namespace ThreeEdges.TwoExits
open Finset SimpleGraph BK9 BK9.V3
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
    [dec : DecidableRel G.Adj] {S : Finset V}

theorem ore_contact (o : FiveOreOn G S) (cap : ∀ v ∈ S, degIn G S v ≤ 5) :
    (S.card = 5 ∧ CliqueOn G S) ∨
    ∀ u ∈ lowPart G 4 S, ∃ a, HighAt G S a ∧ G.Adj u a := by
  classical
  revert dec
  induction o with
  | five size cl => exact fun _ => .inl ⟨size,cl⟩
  | @join G S F A K B x y j e s left right =>
    intro inst cap
    have zero := zero_budget_iff.mpr cap
    have le := j.budget_monotone e s
    have eq : budget G S = budget F A + budget K (insert x B) := by omega
    obtain ⟨fx,fy,kx,_,_,dx,dy⟩ := j.zero_growth e s eq
    have ha : A ⊆ S := j.support.symm ▸ subset_union_left
    have hb : B ⊆ S := j.support.symm ▸ subset_union_right
    have hx : HighAt G S x := ⟨ha j.hx,dx⟩
    have hy : HighAt G S y := ⟨ha j.hy,dy⟩
    right
    intro u hu
    obtain ⟨us,du⟩ := mem_filter.mp hu
    have ux : u ≠ x := by rintro rfl; omega
    have uy : u ≠ y := by rintro rfl; omega
    rcases mem_union.mp (j.support.le us) with ua | ub
    · have small : budget F A = 0 := by omega
      rcases left (zero_budget_iff.mp small) with ⟨_,cl⟩ | hit
      · exact ⟨x,hx,((j.edge_child u ua x j.hx).mp (cl u ua x j.hx ux)).resolve_right
          (fun p => p.elim (fun q => ux q.1) (fun q => uy q.1))⟩
      obtain ⟨a,⟨aa,ad⟩,ua'⟩ := hit u (mem_filter.mpr
        ⟨ua,(j.deg_edge_interior ua ux uy).symm.trans du⟩)
      have ax : a ≠ x := by rintro rfl; omega
      have ay : a ≠ y := by rintro rfl; omega
      exact ⟨a,⟨ha aa,(j.deg_edge_interior aa ax ay).trans ad⟩,
        ((j.edge_child u ua a aa).mp ua').resolve_right
          (fun p => p.elim (fun q => ux q.1) (fun q => uy q.1))⟩
    have small : budget K (insert x B) = 0 := by omega
    rcases right (zero_budget_iff.mp small) with ⟨_,cl⟩ | hit
    · rcases (j.split _ ub).mp (cl x (mem_insert_self ..) u (mem_insert_of_mem ub) ux.symm) with a | a
      · exact ⟨x,hx,a.symm⟩
      exact ⟨y,hy,a.symm⟩
    obtain ⟨a,⟨ai,ad⟩,ua⟩ := hit u (mem_filter.mpr
      ⟨mem_insert_of_mem ub,(j.deg_split_interior ub).symm.trans du⟩)
    have ab := (mem_insert.mp ai).resolve_left (by rintro rfl; omega)
    exact ⟨a,⟨hb ab,(j.deg_split_interior ab).trans ad⟩,(j.interior u ub a ab).mp ua⟩

#print axioms ore_contact
end ThreeEdges.TwoExits
