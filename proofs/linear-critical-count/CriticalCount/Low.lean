import BK9.GallaiForest

/-!
# The boundary of an arbitrary subset of the low vertices

Peel off end blocks of the Gallai forest. In a block of size d that is a
clique we remove the attachment vertex as well. It has room for at most
one further edge, so the extra cost is at most two oriented edges.
-/

open Finset BK9.GallaiForest

namespace BK9.Linear

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {H L B : Finset V} {d : ℕ}

omit [DecidableEq V] in
private theorem flip (S T : Finset V) :
    ∑ x ∈ S, degIn G T x = ∑ y ∈ T, degIn G S y := by
  simp only [degIn, anchors, card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by simp only [G.adj_comm]

private theorem split (hs : B ⊆ L) (x : V) :
    degIn G L x = degIn G B x + degIn G (L \ B) x := by
  rw [← degIn_union disjoint_sdiff, union_sdiff_of_subset hs]

omit [DecidableRel G.Adj] in
private theorem terminal (h : L.Nonempty) :
    (∃ x ∈ L, ∀ y ∈ L, ¬ G.Adj x y) ∨ ∃ B b, EndBlock G L B b := by
  classical
  obtain ⟨x,hx⟩ := h
  let C := L.filter (Reach G L x)
  have hc : C ⊆ L := filter_subset _ _
  have hx' : x ∈ C := mem_filter.mpr ⟨hx,.refl⟩
  have step : ∀ z ∈ C, ∀ y ∈ L, G.Adj z y → y ∈ C := by
    intro z hz y hy a
    exact mem_filter.mpr ⟨hy, (mem_filter.mp hz).2.tail ⟨a,hy⟩⟩
  by_cases ht : 2 ≤ C.card
  · right
    have conn : ConnOn G C := by
      refine connOn_of_root hx' fun y hy => ?_
      have r : Reach G L x y := (mem_filter.mp hy).2
      clear hy
      induction r with
      | refl => exact .refl
      | tail r e ih => exact ih.tail ⟨e.1, mem_filter.mpr ⟨e.2,r.tail e⟩⟩
    obtain ⟨B,b,eb,-⟩ := exists_endBlock conn ht hx'
    exact ⟨B,b,eb.subset.trans hc,eb.two_le,eb.twoConn,eb.mem,
      fun v hv hn w hw a => eb.closed v hv hn w (step v (eb.subset hv) w hw a) a⟩
  · left
    refine ⟨x,hx,fun y hy a => a.ne ?_⟩
    exact card_le_one.mp (by omega : C.card ≤ 1) x hx' y (step x hx' y hy a)

private theorem clique_bound (crit : Crit G d H) (size : d+1 < H.card)
    (hs : B ⊆ H) (lo : ∀ x ∈ B, degIn G H x = d) (c : CliqueOn G B) :
    B.card ≤ d := by
  by_contra! bad
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < B.card)
  have a := c.degIn_add_one hx
  have t := (degIn_mono (G := G) hs x).trans_eq (lo x hx)
  obtain ⟨y,hy,hy'⟩ := exists_mem_notMem_of_card_lt_card (show B.card < H.card by omega)
  obtain ⟨z,hz,w,hw,hw',zw⟩ := exists_crossing crit.connOn hs ⟨x,hx⟩ hy hy'
  have pos : 0 < degIn G (H \ B) z := degIn_pos_iff.mpr ⟨w,mem_sdiff.mpr ⟨hw,hw'⟩,zw⟩
  have e := split (G := G) hs z
  rw [lo z hz] at e
  have := c.degIn_add_one hz
  omega

/-- Cost in the degree sum of removing S from L. -/
private def cost (G : SimpleGraph V) [DecidableRel G.Adj] (L S : Finset V) :=
  (∑ x ∈ S, degIn G L x) + ∑ x ∈ S, degIn G (L \ S) x

private theorem peel {b : V} (eb : EndBlock G L B b) :
    cost G L (B.erase b) ≤ ∑ x ∈ B, degIn G B x := by
  unfold cost
  rw [← sum_erase_add _ _ eb.mem]
  apply Nat.add_le_add
  · exact sum_le_sum fun x hx => le_of_eq (eb.degIn_eq (mem_erase.mp hx).2 (mem_erase.mp hx).1)
  · calc
      _ ≤ ∑ x ∈ B.erase b, degIn G {b} x := by
        apply sum_le_sum
        intro x hx
        apply card_le_card
        intro y hy
        obtain ⟨hy,a⟩ := mem_anchors.mp hy
        obtain ⟨hl,hn⟩ := mem_sdiff.mp hy
        have hm := eb.closed x (mem_erase.mp hx).2 (mem_erase.mp hx).1 y hl a
        exact mem_anchors.mpr ⟨mem_singleton.mpr (by
          by_contra he
          exact hn (mem_erase.mpr ⟨he,hm⟩)), a⟩
      _ ≤ _ := by rw [flip, sum_singleton]; exact degIn_mono (erase_subset _ _) b

private theorem peel_large {b : V} (eb : EndBlock G L B b) (c : CliqueOn G B)
    (sz : B.card = d) (dl : ∀ x ∈ L, degIn G L x ≤ d) :
    cost G L B ≤ d * (d-1) + 2 := by
  have e : (∑ x ∈ B, degIn G (L \ B) x) ≤ 1 := by
    rw [← sum_erase_add _ _ eb.mem, sum_eq_zero]
    · have := split (G := G) eb.subset b
      have := dl b (eb.subset eb.mem)
      have := c.degIn_add_one eb.mem
      omega
    · intro x hx
      have := split (G := G) eb.subset x
      have := eb.degIn_eq (mem_erase.mp hx).2 (mem_erase.mp hx).1
      omega
  have s : (∑ x ∈ B, degIn G L x) =
      d * (d-1) + ∑ x ∈ B, degIn G (L \ B) x := by
    have v : ∀ x ∈ B, degIn G L x = (d-1) + degIn G (L \ B) x := by
      intro x hx
      rw [split eb.subset x]
      have := c.degIn_add_one hx
      omega
    rw [sum_congr rfl v, sum_add_distrib, sum_const, smul_eq_mul, sz]
  unfold cost
  omega

private theorem cheap_set (hd : 4 ≤ d) (crit : Crit G d H) (sz : d+1 < H.card)
    (hs : L ⊆ H) (lo : ∀ x ∈ L, degIn G H x = d) (ne : L.Nonempty) :
    ∃ S ⊆ L, S.Nonempty ∧ d * cost G L S ≤ (d * (d-1) + 2) * S.card := by
  rcases terminal (G := G) ne with ⟨x,hx,iso⟩ | ⟨B,b,eb⟩
  · refine ⟨{x}, singleton_subset_iff.mpr hx, singleton_nonempty _, ?_⟩
    have e : degIn G L x = 0 := Nat.eq_zero_of_not_pos fun p => by
      obtain ⟨y,hy,a⟩ := degIn_pos_iff.mp p
      exact iso y hy a
    have z := (degIn_mono (G := G) (sdiff_subset (s := L) (t := {x})) x).trans_eq e
    simp [cost, e, Nat.eq_zero_of_le_zero z]
  have gall : GallaiOn G L :=
    (lowGallai G d H crit).mono fun x hx => mem_filter.mpr ⟨hs hx,lo x hx⟩
  have b2 := eb.two_le
  have bc := card_erase_add_one eb.mem
  have small (t : (∑ x ∈ B, degIn G B x) ≤ (d-1) * (B.erase b).card) :
      ∃ S ⊆ L, S.Nonempty ∧ d * cost G L S ≤ (d * (d-1) + 2) * S.card := by
    refine ⟨B.erase b, (erase_subset _ _).trans eb.subset, card_pos.mp (by omega), ?_⟩
    apply (Nat.mul_le_mul_left d ((peel eb).trans t)).trans
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  rcases eb.clique_or_oddCycle gall with c | o
  · have m := clique_bound crit sz (eb.subset.trans hs) (fun x hx => lo x (eb.subset hx)) c
    rcases m.eq_or_lt with e | t
    · refine ⟨B, eb.subset, ⟨b,eb.mem⟩, ?_⟩
      rw [e, mul_comm _ d]
      exact Nat.mul_le_mul_left _ (peel_large eb c e fun x hx =>
        (degIn_mono hs x).trans_eq (lo x hx))
    · apply small
      have p : ∀ x ∈ B, degIn G B x = (B.erase b).card := fun x hx => by
        have := c.degIn_add_one hx
        omega
      rw [sum_congr rfl p, sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (by omega)
  · apply small
    rw [sum_congr rfl o.2.2.2, sum_const, smul_eq_mul]
    have := o.2.1
    exact le_trans (by omega : B.card * 2 ≤ 3 * (B.erase b).card)
      (Nat.mul_le_mul_right _ (by omega))

private theorem internal (hd : 4 ≤ d) (crit : Crit G d H) (sz : d+1 < H.card)
    (hs : L ⊆ H) (lo : ∀ x ∈ L, degIn G H x = d) :
    d * (∑ x ∈ L, degIn G L x) ≤ (d * (d-1) + 2) * L.card := by
  induction L using Finset.strongInductionOn with
  | _ L ih =>
    rcases L.eq_empty_or_nonempty with rfl | ne
    · simp
    obtain ⟨S,s,sn,b⟩ := cheap_set hd crit sz hs lo ne
    have t := ih (L \ S) (sdiff_ssubset s sn) (sdiff_subset.trans hs)
      (fun x hx => lo x (mem_sdiff.mp hx).1)
    have e : (∑ x ∈ L, degIn G L x) = (∑ x ∈ L \ S, degIn G (L \ S) x) + cost G L S := by
      unfold cost
      rw [← sum_sdiff s, sum_congr (s₁ := L \ S) rfl (fun x _ => split (G := G) s x),
        sum_add_distrib, flip (G := G) (L \ S) S]
      omega
    rw [e, mul_add, ← card_sdiff_add_card_eq_card s, mul_add]
    exact Nat.add_le_add t b

/-- Input 2 of the linear count, for *any* subset of the low vertices. -/
theorem low_edges (hd : 4 ≤ d) (hH : Crit G d H) (hsize : d+1 < H.card)
    (hL : L ⊆ H) (hlow : ∀ x ∈ L, degIn G H x = d) :
    (d-2) * L.card ≤ d * ∑ x ∈ L, degIn G (H \ L) x := by
  have i := internal hd hH hsize hL hlow
  have s : (∑ x ∈ L, degIn G L x) + (∑ x ∈ L, degIn G (H \ L) x) = L.card * d := by
    rw [← sum_add_distrib, sum_congr rfl (fun x _ => (split (G := G) hL x).symm),
      sum_congr rfl hlow, sum_const, smul_eq_mul]
  have e : d * (L.card * d) = (d * (d-1) + 2) * L.card + (d-2) * L.card := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ d)
    rw [show 2 + m - 1 = 1 + m by omega, show 2 + m - 2 = m by omega]
    ring
  rw [← s, mul_add] at e
  omega

end BK9.Linear
