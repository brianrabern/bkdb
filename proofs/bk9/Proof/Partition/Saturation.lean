import Partition.Remainder

/-! # A353 v2 IV §1. Saturation of every critical witness at a primary minimum -/

namespace BK9.V3.Partition

open Finset

variable {V : Type*} [DecidableEq V] {G J : SimpleGraph V}
  {B H W C : Finset V} {x : V}

/-- The witness edge set may omit ambient edges even on its own support. -/
structure Witness (G : SimpleGraph V) (B : Finset V) (J : SimpleGraph V) (W : Finset V) : Prop where
  sub : W ⊆ B
  edges : J ≤ G
  critical : CriticalOn J W

namespace Witness

variable [DecidableRel G.Adj] [DecidableRel J.Adj] (w : Witness G B J W)

include w

theorem anchors_le (x : V) : anchors J W x ⊆ anchors G W x := by
  intro v hv
  obtain ⟨vw, e⟩ := mem_anchors.mp hv
  exact mem_anchors.mpr ⟨vw, w.edges e⟩

theorem lower (hx : x ∈ W) : 4 ≤ degIn G W x :=
  (w.critical.min_degree hx).trans (card_le_card (w.anchors_le x))

theorem large (free : Free G B) : 6 ≤ W.card := by
  obtain ⟨x, hx⟩ := w.critical.crit.nonempty
  have lo := w.lower hx
  have hi := deg_le_erase (G := G) hx
  by_contra fail
  have five : W.card = 5 := by omega
  apply free W w.sub
  refine ⟨?_, five⟩
  intro u hu v hv ne
  have eq := eq_of_subset_of_card_le (anchors_subset_erase G W u)
    ((card_erase_of_mem hu).le.trans (by rw [five]; exact w.lower hu))
  have hit : v ∈ anchors G W u := by
    rw [eq]
    exact mem_erase.mpr ⟨ne.symm, hv⟩
  exact (mem_anchors.mp hit).2

theorem dense : 4 * W.card ≤ incidences G W := by
  calc
    _ = ∑ _v ∈ W, 4 := by simp [Nat.mul_comm]
    _ ≤ _ := sum_le_sum fun _ hv => w.lower hv

theorem no_counted (hc : C ∈ counted G B) : Disjoint C W := by
  by_contra hit
  obtain ⟨_, tree, closed⟩ := mem_counted.mp hc
  have sub := conn_in_closed w.critical.connected w.edges w.sub closed hit
  have sparse := (tree.sparse sub w.critical.crit.nonempty).1
  have := w.dense
  omega

variable [Fintype V]

omit w [Fintype V] in
private theorem erase_deg (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) (x : V) :
    degIn G (W.erase x) x = degIn G W x := by
  unfold degIn
  congr 1
  ext y
  simp only [mem_anchors, mem_erase]
  exact ⟨fun a => ⟨a.1.2, a.2⟩, fun a => ⟨⟨a.2.ne.symm, a.1⟩, a.2⟩⟩

theorem upper (h : Primary G B H) (bound : G.degree x ≤ 9)
    (hx : x ∈ W) : degIn G W x ≤ 5 := by
  have bx := w.sub hx
  have size := w.large h.left
  have er := card_erase_add_one hx
  have gain := connected_gain (notMem_erase x B) (w.critical.two_connected.2 x hx)
    w.edges (erase_subset_erase x w.sub) (card_pos.mp (by omega))
  rw [insert_erase bx, erase_deg] at gain
  have save := h.saving bx
  by_contra large
  have eq : cost G B = cost G (B.erase x) + 5 := by omega
  exact large ((degIn_mono w.sub x).trans (h.opposite bound bx eq).1.le)

theorem remainder (h : Primary G B H) (bound : G.degree x ≤ 9) (hx : x ∈ W)
    (hc : C ∈ counted G (B.erase x)) : Disjoint C (W.erase x) := by
  by_contra hit
  obtain ⟨_, tree, closed⟩ := mem_counted.mp hc
  have sub := conn_in_closed (w.critical.two_connected.2 x hx) w.edges
    (erase_subset_erase x w.sub) closed hit
  have size := w.large h.left
  have er := card_erase_add_one hx
  have sparse := (tree.sparse sub (card_pos.mp (by omega))).2 (by omega)
  have eq := incidence_insert (G := G) (notMem_erase x W)
  rw [insert_erase hx, erase_deg] at eq
  have dense : 4 * (W.erase x).card + degIn G W x ≤ incidences G W := by
    unfold incidences
    rw [← sum_erase_add _ _ hx]
    apply Nat.add_le_add_right
    calc
      _ = ∑ _v ∈ W.erase x, 4 := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun _ hv => w.lower (mem_erase.mp hv).2
  have upper := w.upper h bound hx
  omega

/-- All contacts inside the component of the remaining witness contribute
to the deletion decrease. Here U may be any set in that component. -/
theorem saving (h : Primary G B H) (bound : G.degree x ≤ 9) (hx : x ∈ W)
    {U : Finset V} (sub : U ⊆ B.erase x) (connected : ConnOn G U)
    (meet : ∃ v ∈ U, v ∈ W.erase x) :
    cost G (B.erase x) + degIn G U x ≤ cost G B := by
  rw [← insert_erase (w.sub hx)] -- normalize the right side below
  rw [erase_insert (notMem_erase x B)]
  apply uncounted_gain (notMem_erase x B) sub
  intro C hc
  by_contra hit
  obtain ⟨v, vu, vw⟩ := meet
  have inc := conn_in_closed connected (le_refl G) sub (mem_counted.mp hc).2.2 hit
  exact disjoint_left.mp (w.remainder h bound hx hc) (inc vu) vw

theorem gain (h : Primary G B H) (bound : G.degree x ≤ 9) (hx : x ∈ W) :
    cost G (B.erase x) + degIn G W x ≤ cost G B := by
  have g := uncounted_gain (notMem_erase x B) (erase_subset_erase x w.sub)
    (fun _ => w.remainder h bound hx)
  rw [erase_deg, insert_erase (w.sub hx)] at g
  exact g

theorem saturated (h : Primary G B H) (bound : G.degree x ≤ 9) (hx : x ∈ W)
    (high : 5 ≤ degIn J W x) :
    cost G B = cost G (B.erase x) + 5 ∧ degIn J W x = 5 ∧
      anchors J W x = anchors G B x ∧ G.IsNClique 4 (anchors G H x) := by
  have bx := w.sub hx
  have le : degIn J W x ≤ degIn G W x := card_le_card (w.anchors_le x)
  have upper := w.upper h bound hx
  have gain := w.gain h bound hx
  have save := h.saving bx
  have eq : cost G B = cost G (B.erase x) + 5 := by omega
  obtain ⟨deg, opp, _⟩ := h.opposite bound bx eq
  exact ⟨eq, by omega, eq_of_subset_of_card_le
    ((w.anchors_le x).trans (filter_subset_filter _ w.sub)) (deg.le.trans high), opp⟩

/-- At either endpoint of a witness edge omitted from J the witness
degree is four, but the side degree and deletion decrease are five. -/
theorem omitted (h : Primary G B H) (bound : G.degree x ≤ 9) (hx : x ∈ W)
    {y : V} (hy : y ∈ W) (adj : G.Adj x y) (miss : ¬ J.Adj x y) :
    degIn J W x = 4 ∧ degIn G B x = 5 ∧ cost G B = cost G (B.erase x) + 5 ∧
      G.IsNClique 4 (anchors G H x) := by
  have lt : degIn J W x < degIn G W x :=
    card_lt_card ((ssubset_iff_of_subset (w.anchors_le x)).mpr
      ⟨y, mem_anchors.mpr ⟨hy, adj⟩, fun hm => miss (mem_anchors.mp hm).2⟩)
  have lo := w.critical.min_degree hx
  have upper := w.upper h bound hx
  have gain := w.gain h bound hx
  have save := h.saving (w.sub hx)
  have eq : cost G B = cost G (B.erase x) + 5 := by omega
  obtain ⟨deg, opp, _⟩ := h.opposite bound (w.sub hx) eq
  exact ⟨by omega, deg, eq, opp⟩

end Witness

end BK9.V3.Partition
