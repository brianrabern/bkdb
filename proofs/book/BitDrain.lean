import BitFlow
import BitCycles

/-! # The two-bit argument with arbitrary repeated contacts -/
namespace ThreeEdges.Bits
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static ThreeEdges.Fours ThreeEdges.Cut
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S L H D : Finset V}

def fee (k : ℕ) := if k = 1 then 3 else 2 * k

noncomputable def lost (G : SimpleGraph V) [DecidableRel G.Adj] (H D : Finset V) :=
  ∑ x ∈ H, if x ∈ offers G H D then 0 else fee (degIn G D x)

variable [Fintype V]

/-- Allocate twelve half-units per six exits, before dropping unusable contacts.
Any port taking more than three half-units points strictly downhill. -/
theorem allocate (cap : ∀ x ∈ H, degIn G L x ≤ 3) :
    ∃ (W : Finset V → V → ℕ) (p : Row G L → ℕ),
      (∀ D x, W D x ≤ fee (degIn G D x)) ∧
      (∀ x ∈ H, ∑ d : Row G L, W d.val x ≤ 6) ∧
      (∀ d : Row G L, ∑ x ∈ H, W d.val x = 2 * crossing G d.val H) ∧
      ∀ x ∈ H, ∀ d : Row G L, 3 < W d.val x →
        Down (fun r => ports G H r.val) p x d := by
  classical
  let R := Row G L
  let m := fun (d : R) (x : V) => degIn G d.val x
  have lim (x) (a : x ∈ H) : ∑ d, m d x ≤ 3 := (contact_sum x).trans (cap x a)
  obtain ⟨B,bh,bal,arrows,p,rank⟩ := Flow.split m H lim
  let W := fun D x => if x ∈ B then (if 0 < degIn G D x then 3 else 0) else 2 * degIn G D x
  refine ⟨W,p,?_,?_,?_,?_⟩
  · intro D x
    unfold W fee
    split_ifs <;> omega
  · intro x a
    by_cases b : x ∈ B
    · obtain ⟨i,j,e⟩ := arrows x b
      obtain ⟨u,v,r⟩ := Flow.shape e (lim x a)
      simp only [W,ite_eq_left b]
      change (∑ t, if 0 < m t x then 3 else 0) ≤ 6
      rw [← add_sum_erase _ _ (mem_univ i),
        ← add_sum_erase _ _ (mem_erase.mpr ⟨e.1.symm,mem_univ j⟩)]
      have z (t) (h : t ∈ (univ.erase i).erase j) : m t x = 0 :=
        r t (mem_erase.mp (mem_erase.mp h).2).1 (mem_erase.mp h).1
      rw [sum_eq_zero (fun t h => by simp [z t h])]
      simp [u,v]
    simp only [W,ite_eq_right b,← mul_sum]
    exact Nat.mul_le_mul_left 2 (lim x a)
  · intro d
    rw [crossing,mul_sum,← sum_sdiff bh,← sum_sdiff bh]
    congr 1
    · exact sum_congr rfl (fun x h => ite_eq_right (mem_sdiff.mp h).2)
    refine Eq.trans ?_ (bal d)
    exact sum_congr rfl (fun x h => ite_eq_left h)
  intro x a d big
  have b : x ∉ B := by
    intro b
    simp only [W,ite_eq_left b] at big
    split at big <;> omega
  simp only [W,ite_eq_right b] at big
  have edge (j : R) (h : x ∈ ports G H j.val) (n : j ≠ d) : Flow.Arrow m d j x :=
    ⟨n.symm,show 2 ≤ degIn G d.val x by omega,(mem_filter.mp h).2⟩
  exact ⟨fun j h n => rank x a b _ _ (edge j h n),
    fun i j u n v k => (Flow.unique (edge i u n) (edge j v k) (lim x a)).2⟩

/-- No adjacency restriction on repeated contacts. -/
theorem colour_contacts (ls : L ⊆ lo G S)
    (two : ∀ x ∈ S \ L, degIn G (S \ L) x ≤ 2)
    (join : ∀ x ∈ S \ L, ∀ y ∈ S \ L, ∀ z ∈ S \ L, x ≠ y → G.Adj x z → G.Adj y z → G.Adj x y)
    (three : ∀ x ∈ S \ L, degIn G L x ≤ 3)
    (pieces : ∀ D, Component G L D → Piece G D)
    (small : ∑ d : Row G L, lost G (S \ L) d.val ≤ 11) : ColOn G S 4 := by
  classical
  let U := S \ L
  obtain ⟨W,p,cost,load,total,down⟩ := allocate three
  let w := fun D x => if x ∈ offers G U D then W D x else 0
  have le (D x) : w D x ≤ W D x := by unfold w; split <;> omega
  refine ordered ls two join three w ?_ ?_ p ?_ _ small ?_
  · intro D _ x pos
    by_contra n
    change x ∉ offers G U D at n
    simp [w,n] at pos
  · exact fun x a => (sum_le_sum (fun d _ => le d.val x)).trans (load x a)
  · intro x a y b _ d e _ _
    by_cases k : 3 < w d.val x
    · exact .inr (.inl (down x a d (k.trans_le (le _ _))))
    by_cases l : 3 < w e.val y
    · exact .inr (.inr (down y b e (l.trans_le (le _ _))))
    exact .inl (by omega)
  intro D h
  obtain ⟨conn,_,k⟩ := exits ls h (pieces D h)
  rw [crossing_comm] at k
  have t := total ⟨D,h⟩
  change ∑ x ∈ U, W D x = 2 * crossing G D U at t
  refine ⟨conn,le_trans (show 12 ≤ ∑ x ∈ U, W D x by rw [t]; exact Nat.mul_le_mul_left 2 k) ?_⟩
  unfold lost
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  change W D x ≤ w D x + if x ∈ offers G U D then 0 else fee (degIn G D x)
  unfold w
  split <;> simp [cost D x]

end ThreeEdges.Bits
