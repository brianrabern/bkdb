import Partition.ExitUnique

/-! # A353 v2 V §2. A protected high and the completion of its own four -/

namespace BK9.V3.Partition

open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {B H W P R : Finset V} {x z y w : V}

/-- An H high has all its ambient contacts in the witness. -/
theorem Witness.high_contacts (w : Witness G H J W) (h : Primary G H B)
    (bound : G.degree x ≤ 9) (hx : x ∈ W) (high : 5 ≤ degIn J W x)
    (sub : R ⊆ H) (four : G.IsNClique 4 R) (xr : x ∈ R) : R ⊆ W := by
  have eq := (w.saturated h bound hx high).2.2.1
  intro v hv
  by_cases same : v = x
  · exact same.symm ▸ hx
  have hit : v ∈ anchors J W x := by
    rw [eq]
    exact mem_anchors.mpr ⟨sub hv,four.isClique xr hv (Ne.symm same)⟩
  exact (mem_anchors.mp hit).1

theorem Witness.protected_exit (crit : Witness G H J W) (h : Primary G H B)
    (fill : Filled H B) (m : Reverse.Minimum G) (hx : x ∈ W) (high : 5 ≤ degIn J W x)
    (sub : R ⊆ H) (four : G.IsNClique 4 R) (xr : x ∈ R) (hit : Completes G R w) :
    w ∈ anchors G B x ∧ degIn G (B \ anchors G B x) w = 0 := by
  have wb := (fill w).resolve_left fun wh => h.left _ (insert_subset wh sub) (four.insert hit)
  have wp := mem_anchors.mpr (show w ∈ B ∧ G.Adj x w from ⟨wb,(hit _ xr).symm⟩)
  refine ⟨wp, ?_⟩
  by_contra ne
  have eq := (crit.saturated h (m.degree_le _) hx high).1
  obtain ⟨_, _, data⟩ := h.exit_data m.degree_le (crit.sub hx) eq wp (Nat.pos_of_ne_zero ne)
  have inc : R.erase x ⊆ anchors G (H.erase x) w :=
    fun _ hv => mem_anchors.mpr ⟨erase_subset_erase _ sub hv, hit _ (mem_erase.mp hv).2⟩
  have size : (R.erase x).card = 3 := by rw [card_erase_of_mem xr, four.card_eq]
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (R.erase x).card by omega)
  have vw := crit.high_contacts h (m.degree_le _) hx high sub four xr (mem_erase.mp hv).2
  have two := crit.two_contacts h (m.degree_le _) hx high data (not_disjoint_iff.mpr ⟨v,vw,inc hv⟩)
  have le := degIn_mono (G := G) inc x
  rw [clique_deg four xr] at le
  omega

/-- Five contacts linked to the witness remainder give a full saving.
The adjacent common rows lie in the component of the witness remainder. -/
theorem Witness.shared_gain (crit : Witness G H J W) (h : Primary G H B)
    (bound : G.degree y ≤ 9) (yw : y ∈ W)
    (sub : P ⊆ H) (five : P.card = 5) (hit : Completes G P y)
    (linked : ∀ u ∈ P, u ∈ W ∨ ∃ v ∈ W.erase y, G.Adj u v) :
    cost G H = cost G (H.erase y) + 5 := by
  have inc : P ⊆ H.erase y :=
    fun _ hu => mem_erase.mpr ⟨(hit _ hu).ne.symm, sub hu⟩
  have far (C : Finset V) (count : C ∈ counted G (H.erase y)) : Disjoint C P := by
    apply disjoint_left.mpr
    intro u uc up
    have sep := crit.remainder h bound yw count
    rcases linked u up with uw | ⟨v,vw,e⟩
    · exact disjoint_left.mp sep uc (mem_erase.mpr ⟨(hit _ up).ne.symm,uw⟩)
    have vc := (mem_counted.mp count).2.2 u uc v (erase_subset_erase _ crit.sub vw) e
    exact disjoint_left.mp sep vc vw
  have gain := uncounted_gain (notMem_erase y H) inc far
  have eq : anchors G P y = P := Subset.antisymm (filter_subset _ _)
    (fun _ hu => mem_anchors.mpr ⟨hu, hit _ hu⟩)
  unfold degIn at gain
  rw [insert_erase (crit.sub yw), eq, five] at gain
  exact le_antisymm (h.saving (crit.sub yw)) gain

omit [DecidableRel J.Adj] in
theorem Primary.opp_coincide (h : Primary G H B) (bound : ∀ v, G.degree v ≤ 9)
    (yh : y ∈ H) (eq : cost G H = cost G (H.erase y) + 5)
    (sub : P ⊆ B) (p : G.IsNClique 4 P) (wp : w ∈ P) (hit : G.Adj y w) :
    P = anchors G B y := by
  have next := (h.omit_vertex yh eq).flip
  have hole : Hole B (H.erase y) y :=
    ⟨disjoint_left.mp h.disj yh,notMem_erase _ _⟩
  have four := (h.opposite (bound y) yh eq).2.1
  obtain ⟨Q,u,small⟩ := next.four_ordinary hole (bound y) four.card_eq
  have q := u.only _ (insert_subset_insert y (filter_subset _ _))
    (four.insert fun _ hv => (mem_anchors.mp hv).2)
  have key : Q.erase y = anchors G B y := by rw [← q,erase_insert (by simp)]; rfl
  rw [← key]
  exact next.nonoverlap hole bound u (Or.inl small) sub p
    (by rw [key]; exact not_disjoint_iff.mpr ⟨w,wp,mem_anchors.mpr ⟨sub wp,hit⟩⟩)

end BK9.V3.Partition
