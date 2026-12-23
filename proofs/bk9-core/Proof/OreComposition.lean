import CriticalWitness
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# 5-Ore graphs and their potential (A353 v2 III §4, IX §1)

The sets A and B are disjoint. The edge child F has support A, containing
both x and y. The split child K has support insert x B. Its split vertex
is represented by x. Its incident edges are partitioned between x and y.
All three graphs use the ambient type V, so unchanged vertices keep their names.
-/

namespace BK9.V3
open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]

/-- The manuscript's normalization of the potential as a degree sum. -/
def potential (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℤ :=
  ∑ v ∈ S, (9 - 2 * (degIn G S v : ℤ))

/-- Total excess above degree five. Natural subtraction truncates at zero. -/
def budget (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  ∑ v ∈ S, (degIn G S v - 5)

theorem potential_eq (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    potential G S = 9 * (S.card : ℤ) -
      4 * ((G.induce (↑S : Set V)).edgeFinset.card : ℤ) := by
  have ds : ∑ v ∈ S, degIn G S v = 2 * (G.induce (↑S : Set V)).edgeFinset.card := by
    rw [← sum_degrees_eq_twice_card_edges]
    simp_rw [degree_induce_eq_degIn]
    exact (sum_coe_sort S (degIn G S)).symm
  have eq : ∑ v ∈ S, (degIn G S v : ℤ) =
      2 * ((G.induce (↑S : Set V)).edgeFinset.card : ℤ) := by exact_mod_cast ds
  rw [potential, sum_sub_distrib, ← mul_sum, eq, sum_const, nsmul_eq_mul]
  ring

/-- With degrees four and five the potential counts lows minus highs. -/
theorem CriticalOn.potential_low_high {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (h : CriticalOn G S) (cap : ∀ v ∈ S, degIn G S v ≤ 5) :
    potential G S = ((lowPart G 4 S).card : ℤ) -
      ((S.filter fun v => degIn G S v = 5).card : ℤ) := by
  unfold potential lowPart
  rw [card_filter, card_filter, Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro v hv
  have := h.min_degree hv
  have := cap v hv
  split_ifs <;> omega

/-- An Ore composition, expressed entirely by incidences of its children. -/
structure OreJoin (G : SimpleGraph V) (S : Finset V)
    (F : SimpleGraph V) (A : Finset V) (K : SimpleGraph V) (B : Finset V) (x y : V) : Prop where
  support : S = A ∪ B
  disjoint : Disjoint A B
  hx : x ∈ A
  hy : y ∈ A
  ne : x ≠ y
  missing : ¬ G.Adj x y
  edge_child : ∀ u ∈ A, ∀ v ∈ A, F.Adj u v ↔
    G.Adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x)
  interior : ∀ u ∈ B, ∀ v ∈ B, K.Adj u v ↔ G.Adj u v
  split : ∀ v ∈ B, K.Adj x v ↔ G.Adj x v ∨ G.Adj y v
  separate : ∀ v ∈ B, G.Adj x v → ¬ G.Adj y v
  boundary : ∀ u ∈ A, ∀ v ∈ B, G.Adj u v → u = x ∨ u = y
  first : ∃ v ∈ B, G.Adj x v
  second : ∃ v ∈ B, G.Adj y v

/-- Start with five-cliques and compose by a genuine split and edge deletion. -/
inductive FiveOreOn : SimpleGraph V → Finset V → Prop
  | five {G S} (size : S.card = 5) (clique : CliqueOn G S) : FiveOreOn G S
  | join {G S F A K B x y} (step : OreJoin G S F A K B x y)
      (edge : FiveOreOn F A) (split : FiveOreOn K (insert x B)) : FiveOreOn G S

namespace OreJoin

variable {G F K : SimpleGraph V} {A B S : Finset V} {x y : V}
variable (j : OreJoin G S F A K B x y)

include j

theorem x_out : x ∉ B := disjoint_left.mp j.disjoint j.hx
theorem y_out : y ∉ B := disjoint_left.mp j.disjoint j.hy

theorem size : S.card + 1 = A.card + (insert x B).card := by
  rw [j.support, card_union_of_disjoint j.disjoint, card_insert_of_notMem j.x_out, add_assoc]

variable [DecidableRel G.Adj] [DecidableRel F.Adj] [DecidableRel K.Adj]

omit j in
private theorem degree_restore {a b : V} (hb : b ∈ A) (miss : ¬ G.Adj a b)
    (adj : ∀ v ∈ A, F.Adj a v ↔ G.Adj a v ∨ v = b) :
    degIn F A a = degIn G A a + 1 := by
  have eq : anchors F A a = insert b (anchors G A a) := by
    ext v
    simp only [mem_anchors, mem_insert]
    by_cases hv : v ∈ A
    · rw [adj v hv]
      tauto
    · exact iff_of_false (fun h => hv h.1) (fun h => h.elim
        (fun e => hv (e.symm ▸ hb)) (fun a => hv a.1))
  unfold degIn
  rw [eq, card_insert_of_notMem (fun h => miss (mem_anchors.mp h).2)]

omit [DecidableRel K.Adj] in
theorem deg_x : degIn G S x + 1 = degIn F A x + degIn G B x := by
  have add : degIn F A x = degIn G A x + 1 := by
    apply degree_restore j.hy j.missing
    intro v hv
    simp [j.edge_child x j.hx v hv, j.ne]
  rw [j.support, degIn_union j.disjoint, add]
  omega

omit [DecidableRel K.Adj] in
theorem deg_y : degIn G S y + 1 = degIn F A y + degIn G B y := by
  have add : degIn F A y = degIn G A y + 1 := by
    apply degree_restore j.hx (fun e => j.missing e.symm)
    intro v hv
    simp [j.edge_child y j.hy v hv, j.ne.symm]
  rw [j.support, degIn_union j.disjoint, add]
  omega

omit [DecidableRel F.Adj] in
theorem deg_split : degIn K (insert x B) x = degIn G B x + degIn G B y := by
  have eq : anchors K (insert x B) x = anchors G B x ∪ anchors G B y := by
    ext v
    simp only [mem_anchors, mem_union, mem_insert]
    by_cases h : v ∈ B
    · rw [j.split v h]
      tauto
    · by_cases e : v = x
      · subst v
        simp [j.x_out]
      · simp [h, e]
  have dis : Disjoint (anchors G B x) (anchors G B y) := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    exact j.separate v (mem_anchors.mp hv).1 (mem_anchors.mp hv).2 (mem_anchors.mp hw).2
  unfold degIn
  rw [eq, card_union_of_disjoint dis]

omit [DecidableRel K.Adj] in
theorem deg_edge_interior {v : V} (hv : v ∈ A) (vx : v ≠ x) (vy : v ≠ y) :
    degIn G S v = degIn F A v := by
  have eq : anchors G S v = anchors F A v := by
    ext w
    rw [mem_anchors, mem_anchors, j.support, mem_union]
    by_cases hw : w ∈ A
    · simp [j.edge_child v hv w hw, vx, vy, hw]
    · exact iff_of_false (fun h =>
        (j.boundary v hv w (h.1.resolve_left hw) h.2).elim vx vy) (fun h => hw h.1)
  exact congrArg card eq

omit [DecidableRel F.Adj] in
theorem deg_split_interior {v : V} (hv : v ∈ B) :
    degIn G S v = degIn K (insert x B) v := by
  have at_most : degIn G A v ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha, ea⟩ := mem_anchors.mp ha
    obtain ⟨hb, eb⟩ := mem_anchors.mp hb
    rcases j.boundary a ha v hv ea.symm with rfl | rfl <;>
        rcases j.boundary b hb v hv eb.symm with rfl | rfl
    · rfl
    · exact (j.separate v hv ea.symm eb.symm).elim
    · exact (j.separate v hv eb.symm ea.symm).elim
    · rfl
  have link : 0 < degIn G A v ↔ K.Adj v x := by
    rw [degIn_pos_iff, K.adj_comm, j.split v hv]
    constructor
    · rintro ⟨a, ha, ea⟩
      rcases j.boundary a ha v hv ea.symm with rfl | rfl
      · exact .inl ea.symm
      · exact .inr ea.symm
    · rintro (e | e)
      · exact ⟨x, j.hx, e.symm⟩
      · exact ⟨y, j.hy, e.symm⟩
  have same : degIn G B v = degIn K B v :=
    congrArg card (filter_congr (fun w hw => (j.interior v hv w hw).symm))
  rw [j.support, degIn_union j.disjoint, same]
  have dis : Disjoint ({x} : Finset V) B := disjoint_singleton_left.mpr j.x_out
  rw [← singleton_union, degIn_union dis]
  congr 1
  by_cases e : K.Adj v x
  · have := link.mpr e
    simp [degIn, anchors, filter_singleton, e]
    change degIn G A v = 1
    omega
  · have := mt link.mp e
    rw [show degIn G A v = 0 by omega]
    simp [degIn, anchors, filter_singleton, e]

/-- All degrees except the three involved in the join are preserved. -/
theorem sum_degrees_join {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    (∑ v ∈ S, f (degIn G S v)) + f (degIn F A x) + f (degIn F A y) +
        f (degIn K (insert x B) x) =
    (∑ v ∈ A, f (degIn F A v)) + (∑ v ∈ insert x B, f (degIn K (insert x B) v)) +
        f (degIn G S x) + f (degIn G S y) := by
  have eqA : (∑ v ∈ (A.erase x).erase y, f (degIn G S v)) =
      ∑ v ∈ (A.erase x).erase y, f (degIn F A v) := by
    refine sum_congr rfl ?_
    intro v hv
    obtain ⟨vy, hv'⟩ := mem_erase.mp hv
    obtain ⟨vx, hvA⟩ := mem_erase.mp hv'
    rw [j.deg_edge_interior hvA vx vy]
  have eqB : (∑ v ∈ B, f (degIn G S v)) = ∑ v ∈ B, f (degIn K (insert x B) v) :=
    sum_congr rfl (fun _ hv => congrArg f (j.deg_split_interior hv))
  have hy : y ∈ A.erase x := mem_erase.mpr ⟨j.ne.symm, j.hy⟩
  have splitS : (∑ v ∈ S, f (degIn G S v)) =
      (∑ v ∈ A, f (degIn G S v)) + ∑ v ∈ B, f (degIn G S v) := by
    exact (congrArg (fun U => ∑ v ∈ U, f (degIn G S v)) j.support).trans (sum_union j.disjoint)
  rw [splitS, eqB, ← add_sum_erase _ (fun v => f (degIn G S v)) j.hx,
    ← add_sum_erase _ (fun v => f (degIn G S v)) hy, eqA,
    ← add_sum_erase _ (fun v => f (degIn F A v)) j.hx,
    ← add_sum_erase _ (fun v => f (degIn F A v)) hy, sum_insert j.x_out]
  ac_rfl

/-- The potential drops by five relative to the sum of the children. -/
theorem potential_join :
    potential G S + 5 = potential F A + potential K (insert x B) := by
  have h := j.sum_degrees_join (fun n => 9 - 2 * (n : ℤ))
  unfold potential
  have := j.deg_x
  have := j.deg_y
  have := j.deg_split
  omega

end OreJoin
namespace FiveOreOn

variable {G : SimpleGraph V} {S : Finset V}

/-- Every 5-Ore graph has order congruent to one modulo four. -/
theorem order (h : FiveOreOn G S) : 5 ≤ S.card ∧ S.card % 4 = 1 := by
  induction h with
  | five size _ => omega
  | join j _ _ a b =>
    have := j.size
    omega

variable [dec : DecidableRel G.Adj]

theorem potential_five (h : FiveOreOn G S) : potential G S = 5 := by
  classical
  revert dec
  induction h with
  | @five G S size clique =>
    intro dec
    have degree (v) (hv : v ∈ S) : degIn G S v = 4 := by
      have := clique.degIn_add_one hv
      omega
    have one (v) (hv : v ∈ S) : (9 - 2 * (degIn G S v : ℤ)) = 1 := by
      rw [degree v hv]
      norm_num
    rw [potential, sum_congr rfl one, sum_const, size]
    norm_num
  | @join G S F A K B x y j e s a b =>
    intro dec
    have eq := j.potential_join
    rw [a, b] at eq
    omega

theorem min_degree (h : FiveOreOn G S) : ∀ v ∈ S, 4 ≤ degIn G S v := by
  classical
  revert dec
  induction h with
  | five size clique =>
    intro dec v hv
    have := clique.degIn_add_one hv
    omega
  | @join G S F A K B x y j e s a b =>
    intro dec v hv
    by_cases vx : v = x
    · subst v
      have := a x j.hx
      have := j.deg_x
      have : 0 < degIn G B x := degIn_pos_iff.mpr j.first
      omega
    by_cases vy : v = y
    · subst v
      have := a y j.hy
      have := j.deg_y
      have : 0 < degIn G B y := degIn_pos_iff.mpr j.second
      omega
    rw [j.support, mem_union] at hv
    rcases hv with hv | hv
    · rw [j.deg_edge_interior hv vx vy]
      exact a v hv
    · rw [j.deg_split_interior hv]
      exact b v (mem_insert_of_mem hv)

end FiveOreOn
end BK9.V3
