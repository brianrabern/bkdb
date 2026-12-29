import CycleCount

/-! # How many other lows can the cycles pay for? -/
namespace ThreeEdges.Slots
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static
open ThreeEdges.Fours ThreeEdges.Bits ThreeEdges.Cut
open scoped Classical
variable {V : Type} [DecidableEq V] {S L D H : Finset V}
  {G : SimpleGraph V} [DecidableRel G.Adj]

theorem wide_of_length {b : ℕ} (reg : ∀ i ∈ D, degIn G D i = 2)
    (cap : ∀ x ∈ H, degIn G D x ≤ b) (long : 2 * b < D.card) :
    Wide G H D := by
  refine ⟨reg,fun X hit => ?_⟩
  by_contra! two
  have t := card_le_card (show X ∩ H ⊆ X from inter_subset_left)
  have count := sum_le_sum (s := X ∩ H) fun x a => cap x (mem_inter.mp a).2
  rw [sum_const,smul_eq_mul,← crossing,crossing_comm] at count
  have small := Nat.mul_le_mul_right b (show (X ∩ H).card ≤ 2 by omega)
  have one (i) (a : i ∈ D) : 1 ≤ degIn G (X ∩ H) i := by
    obtain ⟨x,k,g,h⟩ := hit i a
    exact degIn_pos_iff.mpr ⟨x,mem_inter.mpr ⟨k,h⟩,g⟩
  have u := (sum_le_sum one).trans count
  rw [sum_const,smul_eq_mul,mul_one] at u
  omega

theorem Wide.large (ls : L ⊆ lo G S) (d : Component G L D) (w : Wide G (S \ L) D) :
    3 ≤ (S \ L).card := by
  apply w.2
  intro i a
  have t := degrees ls i
  rw [← d.degree a,w.1 _ a,(mem_filter.mp (ls (d.sub a))).2] at t
  obtain ⟨x,h,e⟩ := degIn_pos_iff.mp (by omega : 0 < degIn G (S \ L) i)
  exact ⟨x,h,e,h⟩

variable [Fintype V]

theorem cycle_packing (m : Core G S) (big : 5 < S.card) (ls : L ⊆ lo G S)
    (parts : ∀ D, Component G L D → Wide G (S \ L) D) :
    2 * L.card + 2 ≤ (hi G S).card + 4 * Fintype.card (Row G L) := by
  by_cases pos : L.Nonempty
  · obtain ⟨v,a⟩ := pos
    obtain ⟨D,d,_⟩ := component_exists G a
    have large := (parts _ d).large ls d
    have t := mixed_toll m big ls large (fun B p => .inr (parts B p))
    have k := sum_le_sum (s := univ) (fun j : Row G L => fun _ =>
      show price G j.val ≤ 2 by unfold price;split <;> decide)
    rw [sum_const,smul_eq_mul,card_univ] at k
    have two (i) (h : i ∈ L) : degIn G (S \ L) i = 2 := by
      obtain ⟨C,p,b⟩ := component_exists G h
      have z := degrees ls i
      rw [← p.degree b,(parts C p).1 _ b,(mem_filter.mp (ls h)).2] at z
      omega
    rw [crossing_comm,crossing,sum_congr rfl two,sum_const,smul_eq_mul] at t
    omega
  obtain ⟨v,_⟩ := m.crit.crit.nonempty
  obtain ⟨x,a,_⟩ := other m big v
  obtain ⟨y,b,n⟩ := other m big x
  have := one_lt_card.mpr ⟨y,b,x,a,n⟩
  rw [not_nonempty_iff_eq_empty.mp pos,card_empty]
  omega

/-- The required bound with allowance r follows if the selected
cycles can cover the remaining lows, with four lost per cycle. -/
theorem cycle_balance (m : Core G S) (big : 5 < S.card) (ls : L ⊆ lo G S)
    (parts : ∀ D, Component G L D → Wide G (S \ L) D) (r : ℕ)
    (cover : (lo G S \ L).card + 4 * Fintype.card (Row G L) ≤ L.card + 2 + r) :
    (lo G S).card ≤ (hi G S).card + r := by
  have := cycle_packing m big ls parts
  have := card_sdiff_add_card_eq_card ls
  omega

theorem long_cycles (m : Core G S) (big : 5 < S.card) (ls : L ⊆ lo G S)
    (parts : ∀ D, Component G L D → 11 ≤ D.card ∧ ∀ i ∈ D, degIn G D i = 2) :
    2 * L.card + 2 ≤ (hi G S).card + 4 * Fintype.card (Row G L) := by
  apply cycle_packing m big ls
  intro D d
  exact wide_of_length (b := 5) (parts _ d).2 (fun x a =>
    (degIn_mono (d.sub.trans (ls.trans low_sub)) x).trans (m.degree _ (mem_sdiff.mp a).1))
    (parts _ d).1

end ThreeEdges.Slots
