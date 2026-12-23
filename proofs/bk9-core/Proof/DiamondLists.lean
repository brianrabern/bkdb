import CriticalWitness

/-!
# Colouring a diamond with at most one high vertex

Both lemmas below reproduce lines 400–510 of
borodin-proof-v3/evidence/lean/BK9/UnforcedMixedSize.lean in the user's
archive. The namespace and surrounding declarations here allow an arbitrary
universe and no Fintype instance. check.sh compares the proofs byte for byte.
-/

namespace BK9.V3
open Finset
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Lists `3, 2, 2, 2` on a diamond `p q r s` (edge `pq`, `r, s` nonadjacent common neighbours) can be
coloured. -/
theorem diamond_high_colors {Lp Lq Lr Ls : Finset ℕ} (hp : 3 ≤ Lp.card) (hq : 2 ≤ Lq.card)
    (hr : 2 ≤ Lr.card) (hs : 2 ≤ Ls.card) :
    ∃ a ∈ Lp, ∃ b ∈ Lq, ∃ c ∈ Lr, ∃ d ∈ Ls, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  -- pick from a list avoiding a small set
  have avoid : ∀ (L F : Finset ℕ), F.card < L.card → ∃ x ∈ L, x ∉ F := fun L F h =>
    exists_mem_notMem_of_card_lt_card h
  by_cases hrs : (Lr ∩ Ls).Nonempty
  · obtain ⟨c, hc⟩ := hrs
    obtain ⟨b, hb, hbc⟩ := avoid Lq {c} (by simp; omega)
    obtain ⟨a, ha, hab⟩ := avoid Lp {b, c} ((card_le_two).trans_lt (by omega))
    simp only [mem_insert, mem_singleton, not_or] at hab hbc
    exact ⟨a, ha, b, hb, c, (mem_inter.mp hc).1, c, (mem_inter.mp hc).2, hab.1, hab.2, hab.2, hbc, hbc⟩
  · rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hrs
    obtain ⟨b, hb⟩ := card_pos.mp (show 0 < Lq.card by omega)
    -- `b` misses one of the two lists; that vertex keeps two choices
    have main : ∀ {L₁ L₂ : Finset ℕ}, 2 ≤ L₁.card → 2 ≤ L₂.card → b ∉ L₁ →
        ∃ a ∈ Lp, ∃ c ∈ L₁, ∃ d ∈ L₂, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
      intro L₁ L₂ h1 h2 hb1
      obtain ⟨d, hd, hdb⟩ := avoid L₂ {b} (by simp; omega)
      simp only [mem_singleton] at hdb
      obtain ⟨c₁, hc₁, c₂, hc₂, hc12⟩ := one_lt_card.mp (show 1 < L₁.card by omega)
      by_cases h₁ : ∃ a ∈ Lp, a ∉ ({b, c₁, d} : Finset ℕ)
      · obtain ⟨a, ha, han⟩ := h₁
        simp only [mem_insert, mem_singleton, not_or] at han
        exact ⟨a, ha, c₁, hc₁, d, hd, han.1, han.2.1, han.2.2, fun e => hb1 (e ▸ hc₁), Ne.symm hdb⟩
      · push Not at h₁
        obtain ⟨a, ha, han⟩ := avoid Lp {b, d} ((card_le_two).trans_lt (by omega))
        simp only [mem_insert, mem_singleton, not_or] at han
        have := h₁ a ha
        simp only [mem_insert, mem_singleton] at this
        have hac1 : a = c₁ := by tauto
        exact ⟨a, ha, c₂, hc₂, d, hd, han.1, hac1 ▸ hc12, han.2, fun e => hb1 (e ▸ hc₂), Ne.symm hdb⟩
    by_cases hbr : b ∈ Lr
    · have hbs : b ∉ Ls := fun h => Finset.disjoint_left.mp hrs hbr h
      obtain ⟨a, ha, d, hd, c, hc, h1, h2, h3, h4, h5⟩ := main hs hr hbs
      exact ⟨a, ha, b, hb, c, hc, d, hd, h1, h3, h2, h5, h4⟩
    · obtain ⟨a, ha, c, hc, d, hd, h1, h2, h3, h4, h5⟩ := main hr hs hbr
      exact ⟨a, ha, b, hb, c, hc, d, hd, h1, h2, h3, h4, h5⟩

/-- **The diamond test with one high vertex.**  In a `k`-critical set, if `p, r, s` have degree `k` and `q`
degree at most `k + 1`, and `r, s` are common neighbours of the edge `pq`, then `r, s` are adjacent. -/
theorem Crit.no_diamond_one_high {k : ℕ} {H : Finset V} (hH : Crit G k H) {p q r s : V}
    (hpH : p ∈ H) (hqH : q ∈ H) (hrH : r ∈ H) (hsH : s ∈ H) (lp : degIn G H p = k) (lq : degIn G H q ≤ k + 1)
    (lr : degIn G H r = k) (ls : degIn G H s = k)
    (pq : G.Adj p q) (pr : G.Adj p r) (qr : G.Adj q r) (ps : G.Adj p s) (qs : G.Adj q s)
    (hrs : r ≠ s) : G.Adj r s := by
  by_contra nrs
  set D : Finset V := {p, q, r, s} with hDdef
  have hD : D ⊆ H := by
    intro t ht; simp only [hDdef, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  refine hH.no_choosable hD ⟨p, by simp [hDdef]⟩ ?_
  intro L hL
  have split : ∀ v, degIn G H v = degIn G D v + degIn G (H \ D) v := fun v => by
    rw [← degIn_union (disjoint_sdiff (s := D) (t := H)), union_sdiff_of_subset hD]
  have mp : p ∈ D := by simp [hDdef]
  have mq : q ∈ D := by simp [hDdef]
  have mr : r ∈ D := by simp [hDdef]
  have ms : s ∈ D := by simp [hDdef]
  have kp : 3 ≤ (L p).card := by
    have h1 := hL p mp
    have h2 := split p
    have h3 : 3 ≤ degIn G D p := by
      have : ({q, r, s} : Finset V).card = 3 := card_eq_three.mpr ⟨q, r, s, qr.ne, qs.ne, hrs, rfl⟩
      rw [← this]
      exact le_degIn_of_subset (by intro t; simp [hDdef]; tauto) (by simp [pq, pr, ps])
    omega
  have kq : 2 ≤ (L q).card := by
    have h1 := hL q mq
    have h2 := split q
    have h3 : 3 ≤ degIn G D q := by
      have : ({p, r, s} : Finset V).card = 3 := card_eq_three.mpr ⟨p, r, s, pr.ne, ps.ne, hrs, rfl⟩
      rw [← this]
      exact le_degIn_of_subset (by intro t; simp [hDdef]; tauto) (by simp [pq.symm, qr, qs])
    omega
  have kr : 2 ≤ (L r).card := by
    have h1 := hL r mr
    have h2 := split r
    have h3 : 2 ≤ degIn G D r := by
      rw [← card_pair pq.ne]
      exact le_degIn_of_subset (by intro t; simp [hDdef]; tauto) (by simp [pr.symm, qr.symm])
    omega
  have ks : 2 ≤ (L s).card := by
    have h1 := hL s ms
    have h2 := split s
    have h3 : 2 ≤ degIn G D s := by
      rw [← card_pair pq.ne]
      exact le_degIn_of_subset (by intro t; simp [hDdef]; tauto) (by simp [ps.symm, qs.symm])
    omega
  obtain ⟨a, ha, b, hb, c, hc, d, hd, e1, e2, e3, e4, e5⟩ := diamond_high_colors kp kq kr ks
  obtain ⟨f, fp, fq, fr, fs⟩ : ∃ f : V → ℕ, f p = a ∧ f q = b ∧ f r = c ∧ f s = d :=
    ⟨fun v => if v = p then a else if v = q then b else if v = r then c else d, by simp,
      by simp [pq.ne'], by simp [pr.ne', qr.ne'], by simp [ps.ne', qs.ne', hrs.symm]⟩
  refine ⟨f, ?_, ?_⟩
  · intro t ht
    simp only [hDdef, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · rw [fp]; exact ha
    · rw [fq]; exact hb
    · rw [fr]; exact hc
    · rw [fs]; exact hd
  · intro u hu v hv huv
    simp only [hDdef, mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd huv (G.loopless.irrefl _)
      | exact absurd huv nrs
      | exact absurd huv.symm nrs
      | simp only [fp, fq, fr, fs]; first | assumption | (apply Ne.symm; assumption)

theorem CriticalOn.no_diamond {S : Finset V} (h : CriticalOn G S) {p q r s : V}
    (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) (hs : s ∈ S)
    (lp : degIn G S p = 4) (cq : degIn G S q ≤ 5) (lr : degIn G S r = 4) (ls : degIn G S s = 4)
    (pq : G.Adj p q) (pr : G.Adj p r) (qr : G.Adj q r) (ps : G.Adj p s) (qs : G.Adj q s)
    (ne : r ≠ s) : G.Adj r s :=
  Crit.no_diamond_one_high h.crit hp hq hr hs lp cq lr ls pq pr qr ps qs ne

end BK9.V3
