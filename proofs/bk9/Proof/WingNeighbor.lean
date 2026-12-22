import WingRepeats

/-! # A353 v2 III §3, the common exterior neighbour sees at most one wing row -/

open Finset
namespace BK9.V3.Tips
open Reverse MuleLists MuleLemmas

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B R : Finset V} {u v z p q : V} {c : V → ℕ} {a e : ℕ}

omit [Fintype V] in
private theorem transfer_available (h : e ∉ seen G c R u) (safe : a ≠ e ∨ ¬ G.Adj u z) :
    e ∉ seen G (Function.update c z a) R u := by
  intro i
  obtain ⟨t, ht, edge, eq⟩ := mem_seen.mp i
  by_cases tz : t = z
  · subst t
    rw [Function.update_self] at eq
    exact safe.elim (fun k => k eq) (fun k => k edge)
  rw [Function.update_of_ne tz] at eq
  exact h (mem_seen.mpr ⟨t,ht,edge,eq⟩)

namespace Wings

/-- Only one cross pair p,q has to be prescribed. At the disjoint pair u,v
missing z, any available colour other than the repeat e must occur on both
rows. If e too is available at z it must occur on at least one of those rows,
so the union of the two rows exhausts the palette in this case. -/
theorem neighbor_options (s : Wings G A B) (m : Minimum G)
    (hc : Good G c (off A B)) (hp : p ∈ A \ B) (hq : q ∈ B \ A)
    (hu : u ∈ A \ B) (hv : v ∈ B \ A) (pu : p ≠ u) (qv : q ≠ v)
    (he : e < 8) (ep : e ∉ seen G c (off A B) p) (eq : e ∉ seen G c (off A B) q)
    {x : V} (hx : x ∈ A ∩ B) (hz : z ∈ anchors G (off A B) x)
    (uz : ¬ G.Adj u z) (vz : ¬ G.Adj v z) :
    (range 8 \ seen G c ((off A B).erase z) z).card ≤ 2 := by
  let R := off A B
  let C := range 8 \ seen G c (R.erase z) z
  let U := seen G c R u
  let W := seen G c R v
  have out : z ∈ R := (mem_anchors.mp hz).1
  have changeZ (d : ℕ) (i : d ∈ C) : Good G (Function.update c z d) R := by
    obtain ⟨r,l⟩ := mem_sdiff.mp i
    have g := extend_one (hc.mono (erase_subset z R)) (notMem_erase z R) (mem_range.mp r) l
    rwa [insert_erase out] at g
  have common (d : ℕ) (i : d ∈ range 8) (j : d ∉ U ∪ W) : d = e := by
    rw [mem_union, not_or] at j
    exact s.only_repeat m hc hp hq hu hv pu qv he ep eq (mem_range.mp i) j.1 j.2
  have both : C \ {e} ⊆ U ∩ W := by
    intro d i
    obtain ⟨dc, de⟩ := mem_sdiff.mp i
    have ne : d ≠ e := fun h => de (mem_singleton.mpr h)
    have hit (r : V) (hr : r ∈ wing A B) (rp : r ≠ p) (rq : r ≠ q)
        (rz : ¬ G.Adj r z) : d ∈ seen G c R r := by
      by_contra bad
      have seenZ := s.sees_contact m (changeZ d dc) hp hq hr rp rq he
        (transfer_available ep (.inl ne)) (transfer_available eq (.inl ne)) hx hz
      rw [Function.update_self] at seenZ
      exact transfer_available (a := d) bad (.inr rz) seenZ
    exact mem_inter.mpr ⟨hit _ (left_mem hu) pu.symm (cross_ne hu hq) uz,
      hit _ (right_mem hv) (cross_ne hp hv).symm qv.symm vz⟩
  have l := wing_cost m s.five (mem_sdiff.mp hu).1 B
  have r := wing_cost m s.six (mem_sdiff.mp hv).1 A
  rw [union_comm] at r
  have l' : U.card ≤ 5 := (card_seen_le _ _ _).trans (by unfold R off; omega)
  have r' : W.card ≤ 4 := (card_seen_le _ _ _).trans (by unfold R off; omega)
  have sum := card_union_add_card_inter U W
  have cap := card_le_card both
  change C.card ≤ 2
  by_cases i : e ∈ C
  · have sub : range 8 ⊆ U ∪ W := by
      intro d hd
      by_contra j
      have de := common d hd j
      subst d
      rw [mem_union, not_or] at j
      obtain ⟨P, _, miss, rows⟩ := s.palette m (changeZ e i) hu hv he
        (transfer_available j.1 (.inr uz)) (transfer_available j.2 (.inr vz))
      apply miss
      rw [← (rows x hx).1]
      exact mem_seen.mpr ⟨z, out, (mem_anchors.mp hz).2, Function.update_self ..⟩
    have lower := card_le_card sub
    rw [card_range] at lower
    have n := card_sdiff_add_card_eq_card (singleton_subset_iff.mpr i)
    rw [card_singleton] at n
    omega
  · have lower : range 8 ⊆ insert e (U ∪ W) := by
      intro d hd
      by_cases j : d ∈ U ∪ W
      · exact mem_insert_of_mem j
      exact mem_insert.mpr (.inl (common d hd j))
    have n := (card_le_card lower).trans (card_insert_le ..)
    rw [card_range] at n
    have h : C ⊆ C \ {e} := fun t j =>
      mem_sdiff.mpr ⟨j, fun k => i (mem_singleton.mp k ▸ j)⟩
    have := card_le_card h
    omega

theorem neighbor_bound (s : Wings G A B) (m : Minimum G) (two : (A ∩ B).card = 2)
    (out : z ∈ off A B) (row : ∀ t ∈ A ∩ B, anchors G (off A B) t = {z}) :
    degIn G (wing A B) z ≤ 1 := by
  obtain ⟨⟨u,hu,uz⟩, v,hv,vz⟩ := s.missed_pair m two out row
  have := s.numbers
  obtain ⟨p, i⟩ := card_pos.mp (show 0 < ((A \ B).erase u).card by
    rw [card_erase_of_mem hu]; omega)
  obtain ⟨q, j⟩ := card_pos.mp (show 0 < ((B \ A).erase v).card by
    rw [card_erase_of_mem hv]; omega)
  obtain ⟨pu, hp⟩ := mem_erase.mp i
  obtain ⟨qv, hq⟩ := mem_erase.mp j
  obtain ⟨c, hc, e, he, ep, eq⟩ := s.repeat_pair m hp hq
  have hit (x) (hx : x ∈ A ∩ B) : z ∈ anchors G (off A B) x := by rw [row x hx]; simp
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (A ∩ B).card by omega)
  have cap := s.neighbor_options m hc hp hq hu hv pu qv he ep eq hx (hit _ hx) uz vz
  have n := le_card_sdiff (seen G c ((off A B).erase z) z) (range 8)
  rw [card_range] at n
  have seenCap := (card_seen_le (G := G) c ((off A B).erase z) z).trans
    (degIn_mono (erase_subset ..) z)
  have center := le_degIn_of_subset (G := G) (v := z) (Subset.refl (A ∩ B))
    (fun _ h => (mem_anchors.mp (hit _ h)).2.symm)
  have total := deg_compl m.childMinimal (A ∩ B) z
  have disj : Disjoint (off A B) (wing A B) := sdiff_disjoint.mono_right sdiff_subset
  rw [← split, degIn_union disj] at total
  omega

end Wings

/-- A353 v2 III §3, full shared-edge case. The exterior singleton is the
same at both common vertices and has at most one contact in the two wings. -/
theorem edge_wings (m : Minimum G) (h : G.IsNClique 5 A) (k : G.IsNClique 6 B)
    (two : (A ∩ B).card = 2) :
    (∀ u ∈ A \ B, ∀ v ∈ B \ A, ¬ G.Adj u v) ∧
    ∃ z ∈ off A B, (∀ t ∈ A ∩ B, anchors G (off A B) t = {z}) ∧
      degIn G (wing A B) z ≤ 1 := by
  have s : Wings G A B :=
    ⟨h,k,two.ge,by omega,fun _ i _ j => anticomplete_two m h k two i j⟩
  obtain ⟨z, hz, row⟩ := s.common_neighbor m two
  exact ⟨s.apart,z,hz,row,s.neighbor_bound m two hz row⟩

end BK9.V3.Tips
