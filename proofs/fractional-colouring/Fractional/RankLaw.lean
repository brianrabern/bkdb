import Fractional.Mixture
import Fractional.Tail

/-!
# Rank lower bound

For the fixed pivot v the events indexed by X can share competitors.
Harris multiplies their lower bounds without assuming independence.
Only slots of a single seven-slot test require disjoint competitor sets.
-/

open Finset
open scoped Classical
noncomputable section
namespace FractionalNine
variable {V : Type} [DecidableEq V]

def passes (B : Finset V) (N : V → Finset V) (t : Finset V) : Prop :=
  (B.filter (fun z => ¬ Disjoint (N z) t)).card ≤ 3

lemma passes_anti (B : Finset V) (N : V → Finset V) {t u : Finset V} (h : t ⊆ u) :
    passes B N u → passes B N t := by
  intro hu
  refine le_trans (card_le_card ?_) hu
  intro z hz
  obtain ⟨hz,hd⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hz,fun hh => hd (Disjoint.mono_right h hh)⟩

lemma event_anti (D X : Finset V) (B N : V → Finset V) :
    Antitone (fun t => yes (goodEvent D X B N t)) := by
  intro t u h
  apply yes_mono
  intro he
  exact ⟨Disjoint.mono_right h he.1,fun x hx => passes_anti (B x) N h (he.2 x hx)⟩

lemma tail_nonneg {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) : 0 ≤ tailProb s := by
  have h : 0 ≤ 1-s^2 := by nlinarith [hs.1,hs.2]
  unfold tailProb
  apply sum_nonneg
  intro i _
  positivity

theorem event_lower {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (l : List V) (hl : l.Nodup) (D X : Finset V) (B N : V → Finset V) (hd : D ⊆ l.toFinset)
    (hb : ∀ x ∈ X, (B x).card = 7)
    (hn : ∀ x ∈ X, ∀ z ∈ B x, N z ⊆ l.toFinset ∧ (N z).card ≤ 2)
    (hp : ∀ x ∈ X, ∀ z ∈ B x, ∀ w ∈ B x, z ≠ w → Disjoint (N z) (N w)) :
    s^D.card * tailProb s^X.card ≤ ber s l (fun t => yes (goodEvent D X B N t)) := by
  induction X using Finset.induction_on with
  | empty => simp [goodEvent,ber_avoid l hl s D hd]
  | @insert x X hx ih =>
    have hsx : ∀ z ∈ X, z ∈ insert x X := fun _ hz => mem_insert_of_mem hz
    have h1 := ih (fun z hz => hb z (hsx z hz)) (fun z hz => hn z (hsx z hz))
      (fun z hz => hp z (hsx z hz))
    have h2 := tail_lower hs l hl (B x) N (hb x (mem_insert_self _ _))
      (hn x (mem_insert_self _ _)) (hp x (mem_insert_self _ _))
    have ha : Antitone (fun t => yes (passes (B x) N t)) :=
      fun _ _ h => yes_mono (passes_anti _ _ h)
    have he : (fun t => yes (goodEvent D (insert x X) B N t)) =
        fun t => yes (goodEvent D X B N t) * yes (passes (B x) N t) := by
      funext t
      rw [← yes_and]
      simp only [goodEvent,passes,forall_mem_insert]
      apply congrArg yes
      apply propext
      tauto
    rw [he, card_insert_of_notMem hx, pow_succ, ← mul_assoc]
    exact (mul_le_mul h1 h2 (tail_nonneg hs)
      (ber_nonneg l hs (fun _ => yes_nonneg _))).trans (harris l hs (event_anti _ _ _ _) ha)

theorem rankLaw (V : Type) [Fintype V] [DecidableEq V] : RankLaw V := by
  obtain ⟨I, inst, μ, r, inj, first⟩ := ordering V
  refine ⟨I, inst, μ, r, inj, ?_⟩
  intro v D X B N hv hdeg hb hn hp
  let l := (univ.erase v).toList
  have hs : ∀ A : Finset V, v ∉ A → A ⊆ l.toFinset := by
    intro A h
    unfold l
    rw [toList_toFinset]
    intro x hx
    exact mem_erase.mpr ⟨by rintro rfl; contradiction, mem_univ x⟩
  have hcont : Continuous (fun s : ℝ => s^(9-X.card) * tailProb s ^ X.card) := by
    simp only [tail_expand]
    fun_prop
  rw [mixture μ r v inj (first v) (goodEvent D X B N), rankIntegral]
  refine intervalIntegral.integral_mono_on (by norm_num) (hcont.intervalIntegrable _ _)
    ((ber_cont l (fun t => yes (goodEvent D X B N t))).intervalIntegrable _ _) ?_
  intro s h
  have hsle : s ^ (9-X.card) ≤ s^D.card :=
    pow_le_pow_of_le_one h.1 h.2 (by omega)
  exact (mul_le_mul_of_nonneg_right hsle (pow_nonneg (tail_nonneg h) _)).trans
    (event_lower h l (nodup_toList _) D X B N (hs D hv) hb
      (fun x hx z hz => ⟨hs _ (hn x hx z hz).1,(hn x hx z hz).2⟩) hp)

end FractionalNine
