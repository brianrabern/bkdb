import HistoriesReference

/-! VIII §2. At the fifth cyclic contact, charge each lost counted
component to a contact outside the witness, avoiding the chosen fifth one. -/

namespace BK9.V3.Histories
open Finset GallaiForest BK9.V3.Partition

variable {V : Type} [DecidableEq V] {G M : SimpleGraph V}
  [DecidableRel G.Adj] {W H B C D : Finset V} {v u : V}

theorem loss_avoids (edge : Cyclic G H v u) (lostC : C ∈ lost G (H.erase v) v) :
    ∃ y ∈ C, G.Adj v y ∧ y ≠ u := by
  obtain ⟨y,hy,adj⟩ := lost_touches lostC
  by_cases eq : y = u
  case neg => exact ⟨y,hy,adj,eq⟩
  subst y
  have closed := (mem_counted.mp (mem_sdiff.mp lostC).1).2.2
  obtain ⟨z,hz,ne,path⟩ := edge.2.2
  refine ⟨z,?_,(mem_anchors.mp hz).2,ne⟩
  clear hz ne
  induction path with
  | refl => exact hy
  | tail _ e ih => exact closed _ ih _ e.2 e.1

variable [Fintype V]

theorem fifth_gain (m : Reverse.Minimum G) (h : Primary G H B)
    (w : Witness G H M W) (hv : v ∈ W) (edge : Cyclic G H v u) (out : u ∉ W) :
    cost G (H.erase v) + degIn G W v + 1 ≤ cost G H := by
  classical
  let _ : Nonempty V := ⟨v⟩
  let A := insert u (anchors G W v)
  have inc : A ⊆ anchors G H v :=
    insert_subset edge.2.1 (filter_subset_filter _ w.sub)
  have size : A.card = degIn G W v + 1 :=
    card_insert_of_notMem (fun hh => out (mem_anchors.mp hh).1)
  choose! f mem adj diff using
    (fun (C : Finset V) (hC : C ∈ lost G (H.erase v) v) => loss_avoids edge hC)
  have before (C) (hc : C ∈ lost G (H.erase v) v) : C ∈ counted G (H.erase v) :=
    (mem_sdiff.mp hc).1
  have le : (lost G (H.erase v) v).card ≤ (anchors G H v \ A).card := by
    apply card_le_card_of_injOn f
    · intro C hc
      have here := (mem_counted.mp (before C hc)).1 (mem C hc)
      refine mem_sdiff.mpr ⟨mem_anchors.mpr ⟨(mem_erase.mp here).2,adj _ hc⟩,?_⟩
      intro hit
      have member := (mem_anchors.mp ((mem_insert.mp hit).resolve_left (diff C hc))).1
      exact disjoint_left.mp (w.remainder h (m.degree_le _) hv (before C hc))
        (mem C hc) (mem_erase.mpr ⟨(mem_erase.mp here).1,member⟩)
    intro C hc E he eq
    exact counted_unique (before C hc) (before E he) (mem C hc) (eq.symm ▸ mem E he)
  have tally := card_sdiff_add_card_eq_card inc
  rw [size] at tally
  have eq := balance G (H.erase v) v
  rw [insert_erase (w.sub hv)] at eq
  unfold cost
  rw [edges_erase (w.sub hv)]
  unfold degIn at *
  omega

theorem cyclic_five (m : Reverse.Minimum G) (h : Primary G H B)
    (w : Witness G H M W) (hv : v ∈ W) (five : 5 ≤ (cyclicRows G H v).card) :
    cost G H = cost G (H.erase v) + 5 ∧ degIn G H v = 5 ∧ G.IsNClique 4 (anchors G B v) := by
  classical
  have upper := h.saving (w.sub hv)
  have gain := w.gain h (m.degree_le _) hv
  have lower := w.lower hv
  have eq : cost G H = cost G (H.erase v) + 5 := by
    by_cases big : 5 ≤ degIn G W v
    · omega
    obtain ⟨u,hu,miss⟩ := exists_mem_notMem_of_card_lt_card
      ((show (anchors G W v).card < 5 from Nat.lt_of_not_ge big).trans_le five)
    have e := mem_cyclicRows.mp hu
    have out : u ∉ W := fun hw => miss (mem_anchors.mpr ⟨hw,(mem_anchors.mp e.2.1).2⟩)
    have := fifth_gain m h w hv e out
    omega
  have opp := h.opposite (m.degree_le _) (w.sub hv) eq
  exact ⟨eq,opp.1,opp.2.1⟩

theorem cyclic_bounds (m : Reverse.Minimum G) (h : Primary G H B)
    (w : Witness G H M W) (hv : v ∈ W) :
    4 ≤ (cyclicRows G H v).card ∧ (cyclicRows G H v).card ≤ 5 := by
  classical
  refine ⟨witness_four w hv,?_⟩
  by_contra! fail
  exact fail.not_ge ((card_le_card cyclic_sub).trans (cyclic_five m h w hv fail.le).2.1.le)

theorem partial_four (m : Reverse.Minimum G) (h : Primary G H B)
    (w : Witness G H M W) (hv : v ∈ W) (part : PartialContact G B v u) :
    (cyclicRows G H v).card = 4 := by
  apply le_antisymm _ (cyclic_bounds m h w hv).1
  by_contra! fail
  have four := (cyclic_five m h w hv fail).2.2
  exact part.incomplete _ (filter_subset _ _) four (mem_anchors.mpr ⟨part.mem,part.adj⟩)
    (fun _ hit => (mem_anchors.mp hit).2)

end BK9.V3.Histories
