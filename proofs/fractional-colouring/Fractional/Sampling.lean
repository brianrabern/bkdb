import Fractional.Reed

/-!
# Finite sampling and local marginal estimates

All laws here are finite with rational atom weights. Separate the outside rank
selection from choosing the transversal inside the available parts of the blocks.
-/

open Finset
open scoped Classical
noncomputable section

namespace FractionalNine

structure Law (I : Type) [Fintype I] where
  mass : I → ℚ
  pos : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1

variable {I : Type} [Fintype I] (μ : Law I)

def Law.avg (f : I → ℚ) : ℚ := ∑ i, μ.mass i * f i

theorem Law.mono {f g : I → ℚ} (h : ∀ i, f i ≤ g i) : μ.avg f ≤ μ.avg g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (μ.pos i)

@[simp] theorem Law.const (a : ℚ) : μ.avg (fun _ => a) = a := by
  rw [Law.avg, ← sum_mul, μ.total, one_mul]

theorem Law.lo {a : ℚ} {f : I → ℚ} (h : ∀ i, a ≤ f i) : a ≤ μ.avg f :=
  (μ.const a).symm.le.trans (μ.mono h)

theorem Law.hi {a : ℚ} {f : I → ℚ} (h : ∀ i, f i ≤ a) : μ.avg f ≤ a :=
  (μ.mono h).trans (μ.const a).le

theorem Law.add (f g : I → ℚ) : μ.avg (fun i => f i + g i) = μ.avg f + μ.avg g := by
  simp only [Law.avg, mul_add, sum_add_distrib]

theorem Law.scale (a : ℚ) (f : I → ℚ) : μ.avg (fun i => a * f i) = a * μ.avg f := by
  unfold Law.avg
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem Law.sum {X : Type} (S : Finset X) (f : I → X → ℚ) :
    μ.avg (fun i => ∑ x ∈ S, f i x) = ∑ x ∈ S, μ.avg (fun i => f i x) := by
  simp only [Law.avg, mul_sum]
  rw [sum_comm]

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableRel G.Adj] in
theorem Law.mix {p : I → V → ℚ} (h : ∀ i, Covers G 1 (p i)) :
    Covers G 1 (fun v => μ.avg (fun i => p i v)) := by
  unfold Covers at h
  choose J inst S q h using h
  let : ∀ i, Fintype (J i) := inst
  refine ⟨Σ i, J i, inferInstance, fun x => S x.1 x.2,
    fun x => μ.mass x.1 * q x.1 x.2, ?_, ?_, ?_, ?_⟩
  · exact fun x => (h x.1).1 x.2
  · exact fun x => mul_nonneg (μ.pos x.1) ((h x.1).2.1 x.2)
  · rw [Fintype.sum_sigma]
    simp only [← mul_sum]
    exact μ.hi (f := fun i => ∑ j, q i j) (fun i => (h i).2.2.1)
  · intro v
    rw [Fintype.sum_sigma]
    apply sum_le_sum
    intro i _
    refine le_trans (mul_le_mul_of_nonneg_left ((h i).2.2.2 v) (μ.pos i)) ?_
    rw [mul_sum]
    exact sum_le_sum fun j _ => by dsimp; split <;> simp

def publicNbr (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :=
  (G.neighborFinset v).filter (Outside G)

def blockCount (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :=
  ((G.neighborFinset v).filter (fun u => ¬ Outside G u)).card

def bit (T : Finset V) (v : V) : ℚ := if v ∈ T then 1 else 0

def available (G : SimpleGraph V) (T B : Finset V) : Finset V :=
  B.filter (fun x => ∀ v ∈ T, ¬ G.Adj x v)

structure Good (G : SimpleGraph V) (T : Finset V) : Prop where
  outside : ∀ v ∈ T, Outside G v
  stable : G.IsIndepSet T
  space : ∀ B, G.IsNClique 8 B → 4 ≤ (available G T B).card

/-- An outside stable-set distribution before thinning. -/
def RankSelection (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ (I : Type) (_ : Fintype I) (μ : Law I) (T : I → Finset V),
    (∀ i, Good G (T i)) ∧ ∀ v, Outside G v →
      rankIntegral (blockCount G v) ≤ (μ.avg (fun i => bit (T i) v) : ℝ)

/-- Marginal constraints for completing one deterministic outside choice. -/
structure Completion (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (p : V → ℚ) :
    Prop where
  cover : Covers G 1 p
  outer : ∀ v, Outside G v → p v = bit T v
  upper : ∀ B, G.IsNClique 8 B → ∀ v ∈ B, p v ≤ 1/4
  lower : ∀ B, G.IsNClique 8 B → ∀ v ∈ B, 1 ≤ 8*p v + ∑ u ∈ publicNbr G v, bit T u
  weight : ∀ B, G.IsNClique 8 B → 1 ≤ ∑ v ∈ B, p v

lemma nbr_size (deg : ∀ v, G.degree v ≤ 9) {B} (hb : G.IsNClique 8 B)
    {v} (hv : v ∈ B) : (publicNbr G v).card ≤ 2 := by
  apply le_trans _ (outside_limit deg hb hv)
  apply card_le_card
  intro u hu
  obtain ⟨h1,h2⟩ := mem_filter.mp hu
  exact mem_sdiff.mpr ⟨mem_insert_of_mem h1, h2 B hb⟩

lemma nbr_size_across (sep : Separated G) (deg : ∀ v, G.degree v ≤ 9) {B C}
    (hb : G.IsNClique 8 B) (hc : G.IsNClique 8 C) {v u} (hv : v ∈ B) (hu : u ∈ C)
    (h : u ∈ closed G v \ B) : (publicNbr G u).card ≤ 1 := by
  have hvu : v ≠ u := by rintro rfl; exact (mem_sdiff.mp h).2 hv
  have hadj := (G.mem_neighborFinset v u).mp
    ((mem_insert.mp (mem_sdiff.mp h).1).resolve_left (Ne.symm hvu))
  have hvc : v ∉ C := by
    intro h'
    have hcb := large_inside deg sep hc.isClique (by rw [hc.card_eq]; decide) hb h' hv
    exact (mem_sdiff.mp h).2 (hcb hu)
  have hi : insert v (publicNbr G u) ⊆ closed G u \ C := by
    intro w hw
    rcases mem_insert.mp hw with rfl | h'
    · exact mem_sdiff.mpr ⟨mem_insert_of_mem ((G.mem_neighborFinset u _).mpr hadj.symm),hvc⟩
    · obtain ⟨h1,h2⟩ := mem_filter.mp h'
      exact mem_sdiff.mpr ⟨mem_insert_of_mem h1,h2 C hc⟩
  have hn : v ∉ publicNbr G u := fun h' => (mem_filter.mp h').2 B hb hv
  have hh := (card_le_card hi).trans (outside_limit deg hc hu)
  rw [card_insert_of_notMem hn] at hh
  omega
