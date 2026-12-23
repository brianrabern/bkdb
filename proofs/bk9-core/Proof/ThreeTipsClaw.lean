import ThreeTipsBudget

/-! A353 v2 XII §1. The new claw on B costs at most b-4. -/

namespace BK9.V3.Partition.ThreeTips
open Finset

variable {V : Type} [DecidableEq V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj]
  {H B P W Y C Q A : Finset V} {x p y : V}

theorem add_edges (dis : Disjoint Q A) {k : ℕ} (num : incidences G Q = 2 * k) :
    edges G (Q ∪ A) = edges G A + k + crossing G A Q := by
  have eq : incidences G (Q ∪ A) = incidences G Q + incidences G A + 2 * crossing G A Q := by
    have same := crossing_comm G Q A
    unfold incidences crossing at *
    rw [sum_union dis]
    simp_rw [degIn_union dis,sum_add_distrib]
    omega
  unfold edges
  rw [eq,num]
  omega

theorem clique_incidences {k : ℕ} (cl : G.IsNClique k Q) :
    incidences G Q = k * (k-1) := by
  have each (u) (hu : u ∈ Q) : degIn G Q u = k-1 := by
    have eq : anchors G Q u = Q.erase u := Subset.antisymm (anchors_subset_erase ..)
      (fun _ h => mem_anchors.mpr ⟨(mem_erase.mp h).2,cl.isClique hu
        (mem_erase.mp h).2 (mem_erase.mp h).1.symm⟩)
    rw [degIn,eq,card_erase_of_mem hu,cl.card_eq]
  rw [incidences,sum_const_nat each,cl.card_eq]

omit [DecidableEq V] in
theorem zero_deg (no : ∀ u ∈ A, ¬ G.Adj y u) : degIn G A y = 0 :=
  card_eq_zero.mpr (filter_eq_empty_iff.mpr no)

def claw (B P Y : Finset V) (p : V) := Y ∪ insert p (B \ P)
def returned (H P Y : Finset V) (p : V) := P.erase p ∪ (H \ Y)

variable [Fintype V]
namespace Display
variable (d : Display G J H B P W Y x) (hp : p ∈ P)
include d

theorem fresh : Disjoint Y B := d.primary.disj.mono_left (d.tips.trans d.w.sub)

theorem isolated (hp : p ∈ P) : degIn G (B \ P) p = 0 :=
  zero_deg fun _ h e => (mem_sdiff.mp h).2
    ((mem_counted.mp d.whole).2.2 _ hp _ (mem_sdiff.mp h).1 e)

include hp

theorem base : insert p (B \ P) ⊆ B := insert_subset (d.sub hp) sdiff_subset

theorem claw_degree (hy : y ∈ Y) :
    degIn G (claw B P Y p) y = 1 + degIn G (B \ P) y ∧ degIn G (claw B P Y p) y ≤ 2 := by
  have a : degIn G Y y = 0 := zero_deg (d.triple.indep _ hy)
  have b : degIn G (insert p (B \ P)) y = degIn G (B \ P) y + 1 := by
    rw [degIn,anchors,filter_insert,ite_eq_left (d.tip hy _ hp),
      card_insert_of_notMem (fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 hp)]
    rfl
  obtain ⟨lo,mid,cap⟩ := d.degrees hy
  rw [claw,degIn_union (d.fresh.mono_right (d.base hp)),a,b]
  omega

theorem claw_free : Free G (claw B P Y p) := by
  intro Q sub five
  apply d.primary.right Q _ five
  intro y hy
  rcases mem_union.mp (sub hy) with yt | h
  · have k := (degIn_mono (G := G) ((erase_subset y Q).trans sub) y).trans
      (d.claw_degree hp yt).2
    rw [clique_deg five hy] at k
    contradiction
  exact d.base hp h

theorem claw_count : counted G (claw B P Y p) ⊆ (counted G B).erase P := by
  intro C hc
  obtain ⟨cs,tree,closed⟩ := mem_counted.mp hc
  have miss (y) (hy : y ∈ Y) : y ∉ C := by
    intro h
    obtain ⟨Q,qc,four,yq,_⟩ := tree.root h
    have k := (degIn_mono (G := G) ((erase_subset y Q).trans (qc.trans cs)) y).trans
      (d.claw_degree hp hy).2
    rw [clique_deg four yq] at k
    contradiction
  have out : p ∉ C := by
    intro pc
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < Y.card by rw [d.triple.size];decide)
    exact miss y hy (closed _ pc _ (mem_union_left _ hy) (d.tip hy _ hp).symm)
  have inc : C ⊆ B \ P := by
    intro u hu
    have k := (mem_union.mp (cs hu)).resolve_left fun h => miss u h hu
    exact (mem_insert.mp k).resolve_left fun e => out (e ▸ hu)
  refine mem_erase.mpr ⟨fun eq => out (eq.symm ▸ hp),
    mem_counted.mpr ⟨inc.trans sdiff_subset,tree,?_⟩⟩
  intro u hu v hv e
  have no : v ∉ P := fun h => (mem_sdiff.mp (inc hu)).2
    ((mem_counted.mp d.whole).2.2 _ h _ (mem_sdiff.mp (inc hu)).1 e.symm)
  exact closed _ hu _ (mem_union_right _ (mem_insert_of_mem (mem_sdiff.mpr ⟨hv,no⟩))) e

theorem claw_edges : edges G (claw B P Y p) + 3 = edges G B + crossing G (B \ P) Y := by
  have old := add_edges (A := B \ P) disjoint_sdiff (k := 6) (clique_incidences d.four)
  have zero : crossing G (B \ P) P = 0 := sum_eq_zero fun _ h => d.isolated h
  rw [union_sdiff_of_subset d.sub,zero] at old
  have num : incidences G Y = 2 * 0 := sum_eq_zero fun _ h => zero_deg (d.triple.indep _ h)
  have eq (y) (hy : y ∈ Y) :
      degIn G (insert p (B \ P)) y = 1 + degIn G (B \ P) y := by
    have k := (d.claw_degree hp hy).1
    rw [claw,degIn_union (d.fresh.mono_right (d.base hp)),
      zero_deg (d.triple.indep _ hy),zero_add] at k
    exact k
  rw [claw,add_edges (d.fresh.mono_right (d.base hp)) num,
    edges_insert (fun h => (mem_sdiff.mp h).2 hp),d.isolated hp,crossing,
    sum_congr rfl eq,sum_add_distrib,sum_const,smul_eq_mul,d.triple.size]
  unfold crossing
  omega

theorem claw_cost :
    cost G (claw B P Y p) + 4 ≤ cost G B + crossing G (B \ P) Y := by
  have le := card_le_card (d.claw_count hp)
  have eq := card_erase_add_one d.whole
  have := d.claw_edges hp
  unfold cost
  omega

end Display
end BK9.V3.Partition.ThreeTips
