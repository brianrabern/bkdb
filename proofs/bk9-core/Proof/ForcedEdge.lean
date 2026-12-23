import OreSeparation
import DensityGap

/-! # A minimal forced equality is a missing edge of an Ore graph -/

namespace BK9.V3
open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {G H : SimpleGraph V} {S R D : Finset V}
variable {u v : V}

/-- Two distinct vertices which agree in every four-colouring. -/
def ForcedPair (G : SimpleGraph V) (R : Finset V) (u v : V) : Prop :=
  u ∈ R ∧ v ∈ R ∧ u ≠ v ∧ ∀ c, FourOn G R c → c u = c v

/-- Adding an absent edge removes exactly four units of potential. -/
theorem OneMissing.potential_drop [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : OneMissing G H R u v) : potential G R = potential H R + 4 := by
  have du : anchors H R u = insert v (anchors G R u) := by
    ext w
    simp only [mem_anchors, mem_insert]
    by_cases hw : w ∈ R
    · rw [h.adj u h.hu w hw]
      simp [h.ne, hw, or_comm]
    · have diff : w ≠ v := fun eq => hw (eq.symm ▸ h.hv)
      tauto
  have dv : anchors H R v = insert u (anchors G R v) := by
    ext w
    simp only [mem_anchors, mem_insert]
    by_cases hw : w ∈ R
    · rw [h.adj v h.hv w hw]
      simp [h.ne.symm, hw, or_comm]
    · have diff : w ≠ u := fun eq => hw (eq.symm ▸ h.hu)
      tauto
  have d (a) (ha : a ∈ R) : degIn H R a = degIn G R a +
      (if a = u then 1 else 0) + (if a = v then 1 else 0) := by
    by_cases au : a = u
    · subst a
      rw [degIn, du, card_insert_of_notMem (fun k => h.missing (mem_anchors.mp k).2)]
      simp [h.ne, degIn]
    by_cases av : a = v
    · subst a
      rw [degIn, dv, card_insert_of_notMem (fun k => h.missing (mem_anchors.mp k).2.symm)]
      simp [h.ne.symm, degIn]
    have eq : anchors H R a = anchors G R a := by
      exact filter_congr fun b hb => by rw [h.adj a ha b hb]; simp [au, av]
    simp [degIn, eq, au, av]
  have sum : degreeSum H R = degreeSum G R + 1 + 1 := by
    unfold degreeSum
    rw [sum_congr rfl d, sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq']
    simp [h.hu, h.hv]
  rw [potential_degreeSum, potential_degreeSum, sum]
  omega

omit [DecidableEq V] in
theorem potential_strict_edges [DecidableRel G.Adj] [DecidableRel H.Adj]
    (edges : ∀ a ∈ R, ∀ b ∈ R, G.Adj a b → H.Adj a b)
    (hu : u ∈ R) (hv : v ∈ R) (e : H.Adj u v) (no : ¬ G.Adj u v) :
    potential H R + 4 ≤ potential G R := by
  classical
  have strict : G.induce (↑R : Set V) < H.induce (↑R : Set V) := by
    apply lt_of_le_not_ge
    · exact fun {a b} ab => edges _ a.property _ b.property ab
    · exact fun le => no (le (show (H.induce (↑R : Set V)).Adj ⟨u, hu⟩ ⟨v, hv⟩ from e))
  have := card_lt_card (edgeFinset_ssubset_edgeFinset.mpr strict)
  rw [potential_eq, potential_eq]
  omega

theorem ForcedPair.missing (forced : ForcedPair G R u v) (col : ColOn G R 4) :
    OneMissing G (G ⊔ fromEdgeSet {s(u,v)}) R u v := by
  obtain ⟨hu, hv, ne, eq⟩ := forced
  obtain ⟨c, b, h⟩ := col
  refine ⟨hu, hv, ne, fun edge => h u hu v hv edge (eq c ⟨b,h⟩), ?_⟩
  intro a _ b _
  rw [sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff]
  have : s(a,b) = s(u,v) → a ≠ b := by
    intro he
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ne
    · exact ne.symm
  tauto

omit [DecidableEq V] in
theorem OneMissing.bad (h : OneMissing G H R u v) (forced : ForcedPair G R u v) :
    ¬ ColOn H R 4 := by
  rintro ⟨c,b,hc⟩
  have old : FourOn G R c := (FourOn.mk b hc).restrict (Subset.rfl)
    (fun a ha b hb e => h.back ha hb e)
  exact hc u h.hu v h.hv ((h.adj _ h.hu _ h.hv).mpr (.inr rfl)) (forced.2.2.2 c old)

theorem OneMissing.spanning (h : OneMissing G H R u v) (sep : ProperSeparation G R)
    (col : ColOn G R 4) (sub : D ⊆ R) (bad : ¬ ColOn H D 4) : D = R := by
  by_contra ne
  have yes : ∃ c, FourOn G D c ∧ (u ∈ D → v ∈ D → c u ≠ c v) := by
    by_cases both : u ∈ D ∧ v ∈ D
    · obtain ⟨c,hc,diff⟩ := sep D (ssubset_of_subset_of_ne sub ne) u both.1 v both.2 h.ne
      exact ⟨c, hc, fun _ _ => diff⟩
    · obtain ⟨c,hc,ok⟩ := col.mono sub
      exact ⟨c, ⟨hc,ok⟩, fun hu hv => (both ⟨hu,hv⟩).elim⟩
  obtain ⟨c, hc, diff⟩ := yes
  apply bad
  refine ⟨c, hc.bound, ?_⟩
  intro a ha b hb e
  rcases (h.adj a (sub ha) b (sub hb)).mp e with a' | pair
  · exact hc.valid a ha b hb a'
  · rcases Sym2.eq_iff.mp pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact diff ha hb
    · exact (diff hb ha).symm

namespace DensityMinimum

variable [Finite V] [DecidableRel G.Adj]

/-- A forced equality minimal under taking subsets comes from a 5-Ore graph
with exactly one edge missing. It has potential nine in the original graph. -/
theorem forced_ore (m : DensityMinimum G S) (sub : R ⊂ S)
    (forced : ForcedPair G R u v) (sep : ProperSeparation G R) :
    5 ≤ R.card ∧ potential G R = 9 ∧ ∃ J, FiveOreOn J R ∧ OneMissing G J R u v := by
  classical
  have col := m.critical.colour_proper sub
  have h := forced.missing col
  let H := G ⊔ fromEdgeSet {s(u,v)}
  obtain ⟨T, ts, J, le, crit, _⟩ := exists_criticalOn (h.bad forced)
  have eq := h.spanning sep col ts (fun c => crit.bad
    (colOn_of_subgraph c (Subset.rfl) (fun _ _ _ _ a => le a)))
  subst T
  have lower := m.proper_lower sub ⟨u, h.hu⟩
  have step : potential G R = potential H R + 4 := h.potential_drop
  have upper := potential_mono_edges (G := J) (H := H) R (fun _ _ _ _ e => le e)
  have bound := m.smaller_order (card_lt_card sub) crit
  have ore : FiveOreOn J R := bound.resolve_right (by omega)
  have exact_p := ore.potential_five
  have induced (a) (ha : a ∈ R) (b) (hb : b ∈ R) : J.Adj a b ↔ H.Adj a b := by
    refine ⟨fun e => le e, ?_⟩
    intro e
    by_contra no
    have := potential_strict_edges (G := J) (H := H)
      (fun _ _ _ _ edge => le edge) ha hb e no
    omega
  have equal : potential G R = 9 := by
    have := potential_mono_edges (G := H) (H := J) R
      (fun a ha b hb => (induced a ha b hb).mpr)
    omega
  exact ⟨crit.order_ge, equal, J, ore, h.hu, h.hv, h.ne, h.missing,
    fun a ha b hb => (induced a ha b hb).trans (h.adj _ ha _ hb)⟩

end DensityMinimum
end BK9.V3
