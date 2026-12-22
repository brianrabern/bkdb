import OreAvoid

/-! # The exterior of an Ore colour-class contraction -/

namespace BK9.V3
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G H : SimpleGraph V}
variable {S R X T Q : Finset V} {f : V → V}

/-- H is the induced graph on the exterior together with the representatives X. -/
structure ContractOn (G H : SimpleGraph V) (R X T : Finset V) (f : V → V) : Prop where
  sub : X ⊆ R
  dis : Disjoint R T
  induced : ∀ a ∈ X ∪ T, ∀ b ∈ X ∪ T, H.Adj a b ↔ (contractClasses G R f).Adj a b

namespace ContractOn
variable (p : ContractOn G H R X T f)
include p

theorem exterior {a b : V} (ha : a ∈ T) (hb : b ∈ T) : H.Adj a b ↔ G.Adj a b :=
  (p.induced a (mem_union_right _ ha) b (mem_union_right _ hb)).trans
    (contractClasses_outside (fun k => disjoint_left.mp p.dis k ha)
      (fun k => disjoint_left.mp p.dis k hb))

theorem clique : CliqueOn H X := by
  intro a ha b hb ne
  exact (p.induced a (mem_union_left _ ha) b (mem_union_left _ hb)).mpr
    (.inl ⟨p.sub ha,p.sub hb,ne⟩)

variable [DecidableRel G.Adj] [DecidableRel H.Adj]
variable [DecidableRel (contractClasses G R f).Adj]

theorem degree {v : V} (hv : v ∈ T) :
    degIn H (X ∪ T) v = degIn (contractClasses G R f) X v + degIn G T v := by
  have eq : anchors H T v = anchors G T v := filter_congr fun _ h => p.exterior hv h
  have link : anchors H X v = anchors (contractClasses G R f) X v :=
    filter_congr fun a h => p.induced v (mem_union_right _ hv) a (mem_union_left _ h)
  rw [degIn_union (p.dis.mono_left p.sub), degIn, link, degIn, eq]
  rfl

/-- Every extra high vertex on expansion uses a distinct lost incidence. -/
theorem highs (qt : Q ⊆ T) :
    (Q.filter fun v => 5 ≤ degIn G (R ∪ T) v).card + crossing (contractClasses G R f) X T ≤
      (Q.filter fun v => 5 ≤ degIn H (X ∪ T) v).card + crossing G R T := by
  have lift (A : SimpleGraph V) [DecidableRel A.Adj] (B : Finset V) :
      (Q.filter fun v => 5 ≤ degIn A B v) = T.filter fun v => v ∈ Q ∧ 5 ≤ degIn A B v := by
    ext v
    simp only [mem_filter]
    exact ⟨fun h => ⟨qt h.1,h⟩,fun h => h.2⟩
  rw [lift G, lift H, card_filter, card_filter, crossing, crossing, ← sum_add_distrib,
    ← sum_add_distrib]
  apply sum_le_sum
  intro v hv
  have := contractClasses_degree (G := G) (f := f) p.sub
    (fun h => disjoint_left.mp p.dis h hv)
  rw [degIn_union p.dis, p.degree hv]
  split_ifs <;> grind

end ContractOn

namespace DensityMinimum
variable [DecidableRel G.Adj] [DecidableRel H.Adj] [Finite V]

theorem ten_on (m : DensityMinimum G S) (sub : T ⊂ S) : TenOn G T :=
  fun _ h => m.ten (Finset.ssubset_of_subset_of_ssubset h sub)

theorem two_highs (m : DensityMinimum G S) (qs : Q ⊆ S) (cl : CliqueOn G Q)
    (four : Q.card = 4) : 2 ≤ (Q.filter fun v => 5 ≤ degIn G S v).card := by
  have eq : (Q.filter fun v => ¬ 5 ≤ degIn G S v) = Q.filter fun v => degIn G S v = 4 := by
    apply filter_congr
    intro v hv
    have := m.critical.min_degree (qs hv)
    omega
  have sum := card_filter_add_card_filter_not (s := Q) (fun v => 5 ≤ degIn G S v)
  rw [eq] at sum
  have := m.two_lows qs cl four
  omega

variable [DecidableRel (contractClasses G R f).Adj]

/-- An Ore contraction omitting at most one incidence and retaining at least
one representative in addition to each lost incidence must be K5. In fact,
the representatives cannot form a singleton even if one incidence is lost. -/
theorem ore_exterior (m : DensityMinimum G S) (sub : R ⊂ S)
    (p : ContractOn G H R X (S \ R) f) (xn : X.Nonempty)
    (h : FiveOreOn H (X ∪ (S \ R)))
    (loose : crossing G R (S \ R) ≤ crossing (contractClasses G R f) X (S \ R) + 1)
    (tight : 2 ≤ X.card →
      crossing G R (S \ R) = crossing (contractClasses G R f) X (S \ R)) :
    2 ≤ X.card ∧ (X ∪ (S \ R)).card = 5 := by
  have ok : TenOn H (S \ R) := (m.ten_on (sdiff_ssubset sub.1
    (xn.mono p.sub))).transfer Subset.rfl (fun _ ha _ hb => (p.exterior ha hb).mp)
  have high (Q : Finset V) (qt : Q ⊆ S \ R) (four : Q.card = 4) (cl : CliqueOn H Q) :
      2 + crossing (contractClasses G R f) X (S \ R) ≤
        (Q.filter fun v => 5 ≤ degIn H (X ∪ (S \ R)) v).card + crossing G R (S \ R) := by
    have cg : CliqueOn G Q := fun a ha b hb ne =>
      (p.exterior (qt ha) (qt hb)).mp (cl a ha b hb ne)
    have bound := p.highs qt
    rw [union_sdiff_of_subset sub.1] at bound
    exact (Nat.add_le_add_right (m.two_highs (qt.trans sdiff_subset) cg four) _).trans bound
  have cut : (X ∪ (S \ R)) \ X = S \ R := union_sdiff_cancel_left (p.dis.mono_left p.sub)
  have many : 2 ≤ X.card := by
    by_contra! small
    have := card_pos.mpr xn
    obtain ⟨x,hx⟩ := card_eq_one.mp (show X.card = 1 by omega)
    have erase : (X ∪ (S \ R)).erase x = S \ R := by
      rw [← sdiff_singleton_eq_erase, ← hx, cut]
    obtain ⟨Q,qt,four,cl,low⟩ := h.avoid_vertex
      (mem_union_left _ (show x ∈ X by simp [hx])) (by rw [erase]; exact ok)
    rw [erase] at qt
    have zero : (Q.filter fun v => 5 ≤ degIn H (X ∪ (S \ R)) v) = ∅ := by
      exact filter_eq_empty_iff.mpr (fun v hv => by rw [low v hv]; decide)
    have step := high Q qt four cl
    rw [zero,card_empty] at step
    omega
  refine ⟨many,?_⟩
  by_contra ne
  obtain ⟨Q,qt,four,cl,one⟩ :=
    h.avoid_clique subset_union_left p.clique (by rw [cut]; exact ok) ne
  rw [cut] at qt
  have := high Q qt four cl
  have := tight many
  omega

end DensityMinimum
end BK9.V3
