import HistoriesCycles

/-! VIII §2. The witness remainder has no cut of size one. Both kinds
of extra fifth contacts are on its side of any surviving one-edge cut. -/

namespace BK9.V3.Histories
open Finset GallaiForest BK9.V3.Partition

variable {V : Type} [DecidableEq V] {G M : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel M.Adj]
  {W S H B D T : Finset V} {a b x y z u v : V} {P : V → Prop}

theorem witness_cycles (w : Witness G S M W) (hu : u ∈ W) :
    anchors G W u ⊆ cyclicRows G S u := by
  intro v hv
  obtain ⟨vw,e⟩ := mem_anchors.mp hv
  apply mem_cyclicRows.mpr
  apply cyclic_of_cut (w.sub hu) (w.sub vw) e
  exact fun _ c => c.constant w.edges w.sub
    (fun _ _ eq dis h k => le_trans (by decide : 2 ≤ 4) (w.critical.cut_lower eq dis h k)) hu vw

theorem witness_four (w : Witness G S M W) (hu : u ∈ W) : 4 ≤ (cyclicRows G S u).card :=
  (w.lower hu).trans (card_le_card (witness_cycles w hu))

omit [DecidableRel G.Adj] in
theorem OneCut.remainder (c : OneCut G S a b P) (w : Witness G H M W) (hx : x ∈ W)
    (le : degIn M W x ≤ 5) (sub : W.erase x ⊆ S) (hu : u ∈ W.erase x) (hv : v ∈ W.erase x) :
    P u ↔ P v :=
  c.constant w.edges sub (fun _ _ eq dis h k => w.critical.erase_cut hx le eq dis h k) hu hv

omit [DecidableRel M.Adj] in
theorem OneCut.two (c : OneCut G S a b P) (hz : z ∈ S) (sub : W ⊆ S)
    (many : 2 ≤ degIn G W z) : ∃ v ∈ W, P z ↔ P v := by
  by_contra no
  have small : (anchors G W z).card ≤ 1 := by
    have ex {u} (hu : u ∈ anchors G W z) : z = a ∧ u = b ∨ z = b ∧ u = a := by
      obtain ⟨mem,e⟩ := mem_anchors.mp hu
      by_contra miss
      exact no ⟨_,mem,c hz (sub mem) e miss⟩
    exact card_le_one_iff.mpr fun h k => by
      have := ex h
      have := ex k
      grind
  exact Nat.not_succ_le_self 1 (many.trans small)

variable [Fintype V] {q r p : Position V} {L : Lift V}

theorem critical_cap (w : Witness G H M W) (hx : x ∈ W) (m : Reverse.Minimum G)
    (h : Primary G H B) : degIn M W x ≤ 5 :=
  (card_le_card (w.anchors_le x)).trans (w.upper h (m.degree_le _) hx)

omit [Fintype V] in
theorem remainder_cycles (w : Witness G H M W) (hx : x ∈ W)
    (le : degIn M W x ≤ 5) (sub : W.erase x ⊆ S) (hu : u ∈ W.erase x) :
    (anchors G W u).erase x ⊆ cyclicRows G S u := by
  intro v hv
  obtain ⟨ne,mem⟩ := mem_erase.mp hv
  obtain ⟨vw,e⟩ := mem_anchors.mp mem
  have i := mem_erase.mpr ⟨ne,vw⟩
  exact mem_cyclicRows.mpr (cyclic_of_cut (sub hu) (sub i) e fun _ c =>
    c.remainder w hx le sub hu i)

omit [Fintype V] in
theorem outside_rule (test : Additional G M q D W x y) (hit : u ∈ anchors G q.H x)
    (out : u ∉ W) :
    Completes G (anchors G q.B x) u ∧
      (2 ≤ degIn G (W.erase x) u ∨ 1 ≤ degIn G (W.erase x) y) := by
  have eq (z) (all : anchors G q.H x = insert z (anchors M W x)) : u = z := by
    rw [all] at hit
    exact (mem_insert.mp hit).resolve_right (fun h => out (mem_anchors.mp h).1)
  cases test with
  | first all => exact (out (all hit)).elim
  | second z _ all comp two => rw [eq z all]; exact ⟨comp,.inl two⟩
  | third z _ all comp _ one => rw [eq z all]; exact ⟨comp,.inr one⟩

theorem neighbour_rule (rule : Rule G M p q D W x y) (m : Reverse.Minimum G)
    (t : Tied G p q) (w : Witness G (q.H \ D) M W) (hx : x ∈ W)
    (hit : u ∈ anchors G q.H x) :
    u ∈ W ∨ Completes G (anchors G q.B x) u ∧
      (2 ≤ degIn G (W.erase x) u ∨ 1 ≤ degIn G (W.erase x) y) := by
  by_cases hw : u ∈ W
  · exact .inl hw
  exact .inr (outside_rule ((rule.inside m t w hx).resolve_left (fun h => hw (h hit))).1 hit hw)

theorem residual_sub (act : Initiate G p D q x y r) (m : Reverse.Minimum G) (sub : T ⊆ D) :
    (q.H \ T).erase x ⊆ r.H \ T := by
  rw [(act.reduced m sub).1]; exact subset_insert _ _

theorem bypass (act : Initiate G p D q x y r) (m : Reverse.Minimum G)
    (sub : T ⊆ D) (ha : a ∈ q.H) (hb : b ∈ q.H) (c : OneCut G (r.H \ T) a b P)
    (hu : u ∈ anchors G q.H x) (hv : v ∈ anchors G q.H x) : P u ↔ P v := by
  obtain ⟨M,W,w,hx,dec,rule⟩ := act.test
  have full := w.enlarge sdiff_subset
  have le := critical_cap full hx m (act.source.stable m).primary.flip
  have base := act.reduced m sub
  have incl : W.erase x ⊆ r.H \ T :=
    (erase_subset_erase _ (w.sub.trans (sdiff_subset_sdiff (Subset.refl _) sub))).trans
      (residual_sub act m sub)
  have hy : y ∈ r.H \ T := by rw [base.1]; exact mem_insert_self _ _
  have ya : y ≠ a := fun e => base.2.2.1 (e.symm ▸ ha)
  have yb : y ≠ b := fun e => base.2.2.1 (e.symm ▸ hb)
  have sy (t) (ht : t ∈ r.H \ T) (adj : G.Adj y t) := c.away hy ht adj ya yb
  have attach (z) (hit : z ∈ anchors G q.H x) : ∃ i ∈ W.erase x, P z ↔ P i := by
    have zx := (mem_anchors.mp hit).2.ne.symm
    rcases neighbour_rule rule m act.source w hx hit with inside | ⟨comp,link⟩
    · exact ⟨z,mem_erase.mpr ⟨zx,inside⟩,Iff.rfl⟩
    have zm := (sdiff_subset_sdiff (Subset.refl q.H) sub) (act.clean m hit)
    have here := residual_sub act m sub (mem_erase.mpr ⟨zx,zm⟩)
    rcases link with two|one
    · exact c.two here incl two
    obtain ⟨i,hi⟩ := card_pos.mp one
    obtain ⟨iw,e⟩ := mem_anchors.mp hi
    exact ⟨i,iw,(sy _ here (comp _ ((act.wide m).effect m).hit).symm).symm.trans
      (sy _ (incl iw) e)⟩
  obtain ⟨i,hi,ui⟩ := attach _ hu
  obtain ⟨j,hj,vj⟩ := attach _ hv
  exact ui.trans ((c.remainder full hx le incl hi hj).trans vj.symm)

end BK9.V3.Histories
