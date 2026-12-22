import LastOrdinary

/-! # A high seeing a low four sees at least two members, XV §5.3 -/

namespace BK9.V3
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {J : SimpleGraph V}
    [dec : DecidableRel J.Adj] {S T Q : Finset V} {x y a u : V}

namespace LowTriangle
variable (d : LowTriangle J S T x y) (h : CriticalOn J S) (cap : ∀ v ∈ S, degIn J S v ≤ 5)
include d h cap

theorem four_rest (low : Q ⊆ lowPart J 4 S) (size : Q.card = 4) (cl : CliqueOn J Q) :
    Q ⊆ rest S T x y := by
  intro v hv
  rcases d.low_cases h cap (low hv) with vt | vr
  · obtain ⟨w,hw,out⟩ := exists_mem_notMem_of_card_lt_card (show T.card < Q.card by
      rw [d.size,size]; decide)
    have wr := (d.low_cases h cap (low hw)).resolve_left out
    exact (d.no_cross vt wr (cl _ hv _ hw (fun eq => out (eq ▸ vt)))).elim
  · exact vr

end LowTriangle

theorem LowSplitOn.four_mate (l : LowSplitOn J S) :
    ∀ Q ⊆ lowPart J 4 S, Q.card = 4 → CliqueOn J Q → ∀ a, HighAt J S a →
      ∀ u ∈ Q, J.Adj a u → ∃ v ∈ Q, v ≠ u ∧ J.Adj a v := by
  classical
  revert dec
  induction l with
  | five size cl =>
    intro _ _ _ _ _ _ high
    have := cl.degIn_add_one high.1
    have := high.2
    omega
  | @split G S T x y inst d h cap child ih =>
    intro de Q low size cl a high u hu au
    have same : de = inst := Subsingleton.elim _ _
    subst de
    let L := LowTriangle.rest S T x y
    let K := LowTriangle.reduced G S T x y
    let R := insert x L
    have sub := d.four_rest h cap low size cl
    have j := d.reverse_join h
    have sub' : Q ⊆ lowPart K 4 R := fun _ hv => mem_filter.mpr
      ⟨mem_insert_of_mem (sub hv),(j.deg_split_interior (sub hv)).symm.trans (mem_filter.mp (low hv)).2⟩
    have cl' : CliqueOn K Q := d.reduced_four h sub cl
    obtain ⟨_,_,dx,dy,lowx,_⟩ := d.degrees h (cap _ d.hx) (cap _ d.hy)
    have tip (z : V) (zu : G.Adj z u) (deg : degIn G L z = 2)
        (lift : ∀ v ∈ L, G.Adj z v → K.Adj x v) : ∃ v ∈ Q, v ≠ u ∧ G.Adj z v := by
      have eq : Q = anchors K R x := by
        apply eq_of_subset_of_card_le
        · intro v hv
          have xv : K.Adj x v := by
            by_cases e : u = v
            · exact e ▸ lift _ (sub hu) zu
            exact child.low_cliques _ (mem_filter.mpr ⟨mem_insert_self ..,lowx⟩)
              _ (sub' hu) _ (sub' hv) (fun eq => j.x_out (eq.symm ▸ sub hv))
              (lift _ (sub hu) zu) (cl' _ hu _ hv e)
          exact mem_anchors.mpr ⟨mem_insert_of_mem (sub hv),xv⟩
        · rw [size]; exact lowx.le
      have mem : u ∈ anchors G L z := mem_anchors.mpr ⟨sub hu,zu⟩
      obtain ⟨v,hv⟩ := card_pos.mp (show 0 < ((anchors G L z).erase u).card by
        rw [card_erase_of_mem mem,show (anchors G L z).card = 2 from deg]; decide)
      obtain ⟨ne,hit⟩ := mem_erase.mp hv
      obtain ⟨vl,zv⟩ := mem_anchors.mp hit
      exact ⟨v,eq.symm ▸ (mem_anchors.mpr ⟨mem_insert_of_mem vl,lift _ vl zv⟩ :
        v ∈ anchors K R x),ne,zv⟩
    rcases d.high_cases high with rfl | rfl | ar
    · exact tip _ au dx (fun _ hv e => (j.split _ hv).mpr (.inl e))
    · exact tip _ au dy (fun _ hv e => (j.split _ hv).mpr (.inr e))
    obtain ⟨v,hv,ne,av⟩ := ih Q sub' size cl' a
      ((d.reduced_high h cap).mpr ⟨ar,high⟩) _ hu ((j.interior _ ar _ (sub hu)).mpr au)
    exact ⟨v,hv,ne,(j.interior _ ar _ (sub hv)).mp av⟩

end BK9.V3
