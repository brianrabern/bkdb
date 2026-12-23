import DensityContract

/-! # A proper large set of potential at most twelve leaves a triangle of lows -/

namespace BK9.V3
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G H : SimpleGraph V}
variable {S R X : Finset V} {f : V → V}

theorem CriticalOn.five_clique (h : CriticalOn G S) (size : S.card = 5) : CliqueOn G S := by
  classical
  have hg := h.crit.clique_of_degIn_le (by decide)
    (fun _ hv => by have := degIn_card (G := G) hv; omega)
  exact fun _ ha _ hb ne => hg.1 ha hb ne

namespace DensityMinimum
variable [Finite V] [DecidableRel G.Adj]

theorem split_border (m : DensityMinimum G S) (sub : R ⊂ S) (large : 3 ≤ R.card) :
    ∃ f, ClassMap G R f ∧ ∃ a ∈ border G S R, ∃ b ∈ border G S R, f a ≠ f b := by
  obtain ⟨P,ps,two⟩ := exists_subset_card_eq (show 2 ≤ (border G S R).card by
    have := m.border_three sub large
    omega)
  obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp two
  have ha : a ∈ border G S R := ps (by simp)
  have hb : b ∈ border G S R := ps (by simp)
  obtain ⟨c,hc,d⟩ := m.separate_all R sub a (border_sub ha) b (border_sub hb) ne
  obtain ⟨f,p,rep⟩ := hc.classMap ⟨a,border_sub ha⟩
  exact ⟨f,p,a,ha,b,hb,fun e => d ((rep a (border_sub ha)).symm.trans
    ((congrArg c e).trans (rep b (border_sub hb))))⟩

variable [DecidableRel (contractClasses G R f).Adj]

omit [Finite V] in
theorem link_cost (xs : X ⊆ R) (xn : X.Nonempty) (four : X.card ≤ 4)
    (diff : ∃ a ∈ border G S R, ∃ b ∈ border G S R, f a ≠ f b) :
    12 ≤ potential (contractClasses G R f) X +
      4 * ((crossing G R (S \ R) : ℤ) - crossing (contractClasses G R f) X (S \ R)) := by
  have le := contractClasses_crossing (G := G) (f := f) xs (disjoint_sdiff (t := S))
  by_cases hi : 2 ≤ X.card
  · have := potential_medium (contractClasses G R f) hi four
    omega
  have lower := potential_small (contractClasses G R f) xn four
  by_contra! small
  have kept (w) (hw : w ∈ border G S R) : f w ∈ X := by
    obtain ⟨hr,t,ht,a⟩ := mem_border.mp hw
    exact contractClasses_all_links (G := G) xs disjoint_sdiff (by omega) ht hr a
  obtain ⟨a,ha,b,hb,ne⟩ := diff
  exact ne (card_le_one.mp (show X.card ≤ 1 by omega) _ (kept a ha) _ (kept b hb))

/-- A split border forces the contracted critical witness to be induced and Ore.
The single-representative case then contradicts the low clique bound. -/
theorem contract_five (m : DensityMinimum G S) (sub : R ⊂ S) (low : potential G R ≤ 12)
    (p : ClassMap G R f)
    (diff : ∃ a ∈ border G S R, ∃ b ∈ border G S R, f a ≠ f b)
    (xs : X ⊆ R.image f) (xn : X.Nonempty) (le : H ≤ contractClasses G R f)
    (crit : CriticalOn H (X ∪ (S \ R))) (lt : (X ∪ (S \ R)).card < S.card) :
    ContractOn G H R X (S \ R) f ∧ 2 ≤ X.card ∧ (X ∪ (S \ R)).card = 5 ∧
    crossing G R (S \ R) = crossing (contractClasses G R f) X (S \ R) := by
  classical
  have xr := xs.trans p.image_sub
  have four := (card_le_card xs).trans p.four
  have eq := contractClasses_exact (G := G) (f := f) xr (disjoint_sdiff (t := S))
  rw [union_sdiff_of_subset sub.1] at eq
  have cost := link_cost xr xn four diff
  have large := m.large
  have dh := potential_mono_edges (G := H) (H := contractClasses G R f) (X ∪ (S \ R))
    (fun _ _ _ _ a => le a)
  have ore := (m.smaller_order lt crit).resolve_right (by omega)
  have five := ore.potential_five
  have c : ContractOn G H R X (S \ R) f := by
    refine ⟨xr,disjoint_sdiff,fun a ha b hb => ⟨fun e => le e,?_⟩⟩
    intro e
    by_contra no
    have := potential_strict_edges (G := H) (H := contractClasses G R f)
      (fun _ _ _ _ edge => le edge) ha hb e no
    omega
  have lower := potential_small (contractClasses G R f) xn four
  have cross := contractClasses_crossing (G := G) (f := f) xr (disjoint_sdiff (t := S))
  have full (many : 2 ≤ X.card) :
      crossing G R (S \ R) = crossing (contractClasses G R f) X (S \ R) := by
    have := potential_medium (contractClasses G R f) many four
    omega
  obtain ⟨many,n⟩ := m.ore_exterior sub c xn ore (by omega) full
  exact ⟨c,many,n,full many⟩

/-- The only remaining numerical possibility with at least two exterior
vertices has three low vertices outside and all three edges between them. -/
theorem triangle (m : DensityMinimum G S) (sub : R ⊂ S) (large : 5 ≤ R.card)
    (outside : 2 ≤ (S \ R).card) (low : potential G R ≤ 12) :
    potential G R = 12 ∧ potential G S = 3 ∧ (S \ R).card = 3 ∧
      CliqueOn G (S \ R) ∧ S \ R ⊆ lowPart G 4 S := by
  classical
  have gap (Z) (zs : Z ⊂ S) (rz : R ⊂ Z) : potential G R < potential G Z + 4 := by
    have := m.ten zs (large.trans (card_le_card rz.1))
    omega
  obtain ⟨f,p,diff⟩ := m.split_border sub (by omega)
  obtain ⟨X,xs,xn,H,le,crit,lt⟩ := m.contract_all sub large gap p
  obtain ⟨c,many,n,full⟩ := m.contract_five sub low p diff xs xn le crit lt
  have cl := crit.five_clique n
  have d (v) (hv : v ∈ S \ R) : degIn H (X ∪ (S \ R)) v = 4 := by
    have := cl.degIn_add_one (mem_union_right X hv)
    omega
  have lows : S \ R ⊆ lowPart G 4 S := by
    have zero : ((S \ R).filter fun v => 5 ≤ degIn H (X ∪ (S \ R)) v) = ∅ :=
      filter_eq_empty_iff.mpr (fun v hv => by rw [d v hv]; decide)
    have h := c.highs Subset.rfl
    rw [zero,card_empty,union_sdiff_of_subset sub.1, full] at h
    intro v hv
    have vs := (mem_sdiff.mp hv).1
    refine mem_filter.mpr ⟨vs,?_⟩
    have := m.critical.min_degree vs
    by_contra ne
    have := card_pos.mpr (show ((S \ R).filter fun w => 5 ≤ degIn G S w).Nonempty
      from ⟨v,mem_filter.mpr ⟨hv,by omega⟩⟩)
    omega
  have eq := contractClasses_exact (G := G) (f := f) c.sub c.dis
  rw [union_sdiff_of_subset sub.1, full] at eq
  have five := (m.smaller_order lt crit).upper
  have dh := potential_mono_edges (G := H) (H := contractClasses G R f) (X ∪ (S \ R))
    (fun _ _ _ _ e => le e)
  have sum := card_union_of_disjoint (c.dis.mono_left c.sub)
  have lo := potential_lower (contractClasses G R f) X
  have := m.large
  have two : X.card = 2 := by
    by_contra no
    rw [show X.card = 3 by omega] at lo
    norm_num at lo
    omega
  rw [two] at lo
  norm_num at lo
  exact ⟨by omega,by omega,by omega,
    fun a ha b hb ne => (c.exterior ha hb).mp (cl a (mem_union_right _ ha) b
      (mem_union_right _ hb) ne), lows⟩

end DensityMinimum
end BK9.V3
