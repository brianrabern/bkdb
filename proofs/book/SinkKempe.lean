import SinkSwitch

/-! # The eight contacts follow at most two exterior components -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D Q C Y U H : Finset V} {v w x y z : V} {c d : V → ℕ}
namespace RowFrame
variable {a b : ℕ} (p : RowFrame G D Q Y) (col : FourOn G (Y \ Q) c)
    (ha : a < 4) (hb : b < 4) (ne : a ≠ b)
local notation "E" => ((Y \ Q) \ attached G D Q)
local notation "M" => bichrome E c a b
include p col ha hb ne

theorem follows (k : z ∈ Q.biUnion (anchors G D)) (az : c z = a) :
    ∃ C, Component G M C ∧ ∀ T ⊆ M, Closed G M T →
      ∀ d, FourOn G (Y \ Q) d → (∀ v ∈ E, d v = exchangeOn T c a b v) →
      d z = if C ⊆ T then b else a := by
  obtain ⟨w,m,eq⟩ := contact_formula k
  let f (v : V) : ℤ := (if Equiv.swap a b (c v) = a then w v else 0) -
    (if c v = a then w v else 0)
  have change (T : Finset V) (sub : T ⊆ M) (d) (paint : FourOn G (Y \ Q) d)
      (off : ∀ v ∈ E, d v = exchangeOn T c a b v) :
      (∑ v ∈ T, f v) = 1 - (if d z = a then 1 else 0) := by
    have t := sub.trans (show M ⊆ E from filter_subset ..)
    have e : (∑ v ∈ T, f v) = (∑ v ∈ E, if d v = a then w v else 0) -
        ∑ v ∈ E, if c v = a then w v else 0 := by
      rw [← sum_sub_distrib]
      refine Eq.trans (sum_congr rfl ?_) (sum_subset t ?_)
      · intro v j
        simp only [f,off v (t j),exchangeOn,ite_eq_left j]
      intro v j n
      simp only [off v j,exchangeOn,ite_eq_right n,sub_self]
    have r := eq Y p c col a ha
    have s := eq Y p d paint a ha
    rw [az,ite_eq_left rfl] at r
    omega
  have whole := exchangeOn.valid col ha hb (show bichrome (Y \ Q) c a b ⊆ _ from Subset.rfl)
    (fun _ _ _ i _ => i)
  have zk := p.sub (mem_filter.mp (in_attached k)).1
  have tot : ∑ v ∈ M, f v = 1 := by
    rw [change _ Subset.rfl _ whole (fun v h => by
      simp [exchangeOn,bichrome,h,(mem_sdiff.mp h).1])]
    simp [exchangeOn,bichrome,zk,az,ne.symm]
  have small : FourOn G E c :=
    ⟨fun _ j => col.bound _ (mem_sdiff.mp j).1,
      fun _ j _ l => col.valid _ (mem_sdiff.mp j).1 _ (mem_sdiff.mp l).1⟩
  have pos (T : Finset V) (sub : T ⊆ M) (h : Closed G M T) : 0 ≤ ∑ v ∈ T, f v := by
    obtain ⟨d,paint,off⟩ := p.extend (exchangeOn.valid small ha hb sub h)
    rw [change T sub d paint off]
    split <;> decide
  obtain ⟨C,g,t⟩ := one_component tot pos
  refine ⟨C,g,fun T i j d paint off => ?_⟩
  have r := t T i j
  rw [change T i d paint off] at r
  split_ifs with l
  · have nz : d z ≠ a := by
      have := r.mpr l
      intro h
      simp [h] at this
    by_contra no
    have h := paint.bound _ zk
    have left := eq Y p c col (d z) h
    have right := eq Y p d paint (d z) h
    have same : (∑ v ∈ E, if d v = d z then w v else 0) =
        ∑ v ∈ E, if c v = d z then w v else 0 := by
      apply sum_congr rfl
      intro v m
      rw [off _ m]
      by_cases e : v ∈ T
      · rcases (mem_filter.mp (i e)).2 with u|u <;>
          simp [exchangeOn,e,u,nz.symm,Ne.symm no]
      simp [exchangeOn,e]
    rw [az,ite_eq_right nz.symm] at left
    rw [ite_eq_left rfl,same] at right
    omega
  by_contra bad
  exact l (r.mp (by simp [bad]))

end RowFrame
end ThreeEdges.Support.Policy
