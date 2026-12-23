import TransportTerminal

/-! # A four containing a high supplies a terminal in a low-split graph -/

namespace BK9.V3
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [dec : DecidableRel G.Adj]
    {S Q T U : Finset V} {x y u v : V}

theorem LowSplitOn.terminal_of_four (l : LowSplitOn G S) :
    ∀ Q ⊆ S, Q.card = 4 → CliqueOn G Q → ∀ u ∈ Q, HighAt G S u →
    ∃ v, HighAt G S v ∧ LowTriangle G S (Q.erase u) u v := by
  classical
  revert dec
  induction l with
  | five size cl =>
    intro _ _ _ _ _ _ _ hu
    have := cl.degIn_add_one hu.1
    have := hu.2
    omega
  | @split G S T x y inst d h cap _ ih =>
    intro de Q sub size cl a aq ha
    have same : de = inst := Subsingleton.elim _ _
    subst de
    have cx := cap _ d.hx
    have cy := cap _ d.hy
    obtain ⟨dx,dy,_⟩ := d.degrees h cx cy
    rcases d.high_cases ha with rfl | rfl | ar
    · refine ⟨_,⟨d.hy,dy⟩,?_⟩
      rw [d.four_tip sub size cl aq cx, erase_insert d.x_out]
      exact d
    · refine ⟨_,⟨d.hx,dx⟩,?_⟩
      rw [d.swap.four_tip sub size cl aq cy, erase_insert d.y_out]
      exact d.swap
    · have inc := d.four_disjoint sub size cl cx cy aq ar
      obtain ⟨b,hb,t⟩ := ih _ (inc.trans (subset_insert ..)) size (d.reduced_four h inc cl)
        a aq ((d.reduced_high h cap).mpr ⟨ar,ha⟩)
      obtain ⟨br,high⟩ := (d.reduced_high h cap).mp hb
      exact ⟨b,high,(d.other_terminal h ar br ((erase_subset ..).trans inc)).mpr t⟩

namespace LowTriangle
variable (d : LowTriangle G S T x y)
include d

theorem complete_tip (sub : Q ⊆ S) (size : Q.card = 4) (cl : CliqueOn G Q)
    (hx : x ∈ Q) (cap : degIn G S x ≤ 5) : Q.erase x = T := by
  rw [d.four_tip sub size cl hx cap,erase_insert d.x_out]

/-- Once the first tip and triangle are fixed, the second tip is unique
within this critical subgraph. -/
theorem unique_tip (e : LowTriangle G S T x v) : y = v := by
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < T.card by rw [d.size]; decide)
  have mem : v ∈ anchors G S w := mem_anchors.mpr ⟨e.hy,(e.second _ hw).symm⟩
  rw [d.neighbors hw] at mem
  have inSet := (mem_erase.mp mem).2
  simp only [mem_insert,e.ne.symm,e.y_out,false_or,or_false] at inSet
  exact inSet.symm

theorem unique_display (e : LowTriangle G S U x v) (cap : degIn G S x ≤ 5) :
    T = U ∧ y = v := by
  have eq := d.four_tip (insert_subset e.hx (e.low.trans (filter_subset ..)))
    (by rw [card_insert_of_notMem e.x_out,e.size]) (extend_clique e.clique e.first)
    (mem_insert_self ..) cap
  have same : U = T := by
    have erase := congrArg (fun Q : Finset V => Q.erase x) eq
    simpa only [erase_insert e.x_out,erase_insert d.x_out] using erase
  subst U
  exact ⟨rfl,d.unique_tip e⟩

end LowTriangle
end BK9.V3
