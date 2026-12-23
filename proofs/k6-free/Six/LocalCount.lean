import Six.Order

/-! # Charging repeated destinations to the critical subgraph -/
open Finset
namespace BK9.Six
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {J R S : Finset V}

omit [Fintype V] in
theorem live_inside (sub : highs G S ⊆ highs G J)
    (eq : links G S = links G J) : live G J ⊆ highs G S := by
  intro x hx
  obtain ⟨xj,pos⟩ := mem_filter.mp hx
  by_contra miss
  have k : links G S ≤ ∑ v ∈ (highs G J).erase x, degIn G (highs G J) v :=
    (sum_le_sum (s := highs G S) (fun i _ => degIn_mono (G := G) sub i)).trans
      (sum_le_sum_of_subset (fun i hi => mem_erase.mpr ⟨fun e => miss (e ▸ hi),sub hi⟩))
  have r := sum_erase_add (highs G J) (degIn G (highs G J)) xj
  unfold links at *
  omega

namespace Ledger
variable (w : Ledger G J R)

theorem local_charge (c : Crit G 3 S) (s : S ⊆ J) (inside : live G J ⊆ highs G S) (D : Finset V) :
    let F := w.M.filter fun t => w.dst t = D
    6 * F.card ≤ 6 + ∑ t ∈ F, ((if t ∈ lows G S then 2 else 0) + degIn G (live G J) t) := by
  let F := w.M.filter fun t => w.dst t = D
  have inj : Set.InjOn w.src (F : Set V) := by
    intro t ht u hu e
    obtain ⟨i,r⟩ := mem_filter.mp ht
    obtain ⟨j,p⟩ := mem_filter.mp hu
    by_contra n
    have a := w.cross i j (r.trans p.symm) n
    rw [← e] at a
    exact ((w.book t i).profile w.d w.free).2.2.1 a
  change 6 * F.card ≤ 6 + ∑ t ∈ F, ((if t ∈ lows G S then 2 else 0) + degIn G (live G J) t)
  by_cases small : F.card ≤ 1
  · omega
  have low : ∀ t ∈ F, 2 + (F.card - 1) ≤
      (if t ∈ lows G S then 2 else 0) + degIn G (live G J) t := by
    intro t ht
    have sub : (F.erase t).image w.src ⊆ anchors G (live G J) t := by
      intro x hx
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      obtain ⟨n,j⟩ := mem_erase.mp hu
      obtain ⟨i,r⟩ := mem_filter.mp ht
      obtain ⟨k,p⟩ := mem_filter.mp j
      exact mem_anchors.mpr ⟨w.active _ k,w.cross i k (r.trans p.symm) n.symm⟩
    have l := card_le_card sub
    rw [card_image_of_injOn (inj.mono (show (↑(F.erase t) : Set V) ⊆ ↑F from
      fun _ z => (mem_erase.mp z).2)),card_erase_of_mem ht] at l
    have k : F.card - 1 ≤ degIn G (live G J) t := l
    obtain ⟨x,hx,e⟩ := degIn_pos_iff.mp (show 0 < degIn G (live G J) t by omega)
    have i := ((w.book t (mem_filter.mp ht).1).profile w.d w.free)
    have a := (lift_high w.d w.best.1 s (mem_highs.mp (inside hx))).2
    have m : t ∈ anchors G J x := mem_anchors.mpr ⟨i.1,e.symm⟩
    rw [a] at m
    have v := (mem_anchors.mp m).1
    have sd := degIn_mono (G := G) s t
    have l3 := i.2.2.2
    have tl : t ∈ lows G S := low_mem.mpr ⟨v,by
      have := c.le_degIn v
      omega⟩
    simp only [tl,↓reduceIte]
    omega
  have k := sum_le_sum low
  rw [sum_const,smul_eq_mul] at k
  have bound : 6 * F.card ≤ 6 + F.card * (2 + (F.card - 1)) := by
    by_cases h : F.card ≤ 4
    · interval_cases i : F.card <;> decide
    have := Nat.mul_le_mul_left F.card (show 6 ≤ 2 + (F.card - 1) by omega)
    omega
  omega

theorem local_paths (c : Crit G 3 S) (s : S ⊆ J) (inside : live G J ⊆ highs G S) :
    21 * links G J ≤ 6 * w.destinations.card + 2 * (lows G S).card := by
  have m : ∀ i ∈ w.M, w.dst i ∈ w.destinations := fun _ h => mem_image_of_mem _ h
  have k := sum_le_sum (s := w.destinations) (fun D _ => w.local_charge c s inside D)
  rw [← mul_sum,sum_card_fiberwise_eq_card_filter,filter_true_of_mem m,sum_add_distrib,
    sum_const,smul_eq_mul,sum_fiberwise_of_maps_to m,sum_add_distrib] at k
  have l : (live G J).card ≤ links G J := by
    rw [← live_sum]
    simpa using (sum_le_sum (s := live G J) (fun i hi =>
      (show 1 ≤ degIn G (highs G J) i from (mem_filter.mp hi).2)))
  have r : (∑ t ∈ w.M, if t ∈ lows G S then 2 else 0) ≤ 2 * (lows G S).card := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
    exact Nat.mul_le_mul_left _ (card_le_card (fun _ h => (mem_filter.mp h).2))
  have := w.size
  have := w.budget
  omega

end Ledger
end BK9.Six
