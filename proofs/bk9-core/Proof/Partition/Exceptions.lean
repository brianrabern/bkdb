import Partition.Unique

/-! # A353 v2 IV §2. Exceptional attachments and the second release -/

namespace BK9.V3.Partition

open Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {E F : Finset (V × V)}
  {A Q R : Finset V} {x y : V}

theorem Single.mono {e : V × V} (h : Single G A E e) (sub : F ⊆ E) : Single G A F e := by
  obtain ⟨C, count, hit, only⟩ := h
  exact ⟨C, count, hit, fun f hf => only f (sub hf)⟩

theorem charge_eq_of_single (sub : F ⊆ E)
    (plain : ∀ e ∈ E \ F, Single G A E e) : charge G A F = charge G A E := by
  classical
  choose! T count hit only using plain
  have le : (E \ F).card ≤ (touched G A E \ touched G A F).card := by
    apply card_le_card_of_injOn T
    · intro e he
      refine mem_sdiff.mpr ⟨mem_touched.mpr
        ⟨count e he, e, (mem_sdiff.mp he).1, hit e he⟩, ?_⟩
      intro old
      obtain ⟨_, f, hf, inside⟩ := mem_touched.mp old
      exact (mem_sdiff.mp he).2 (only e he f (sub hf) inside ▸ hf)
    intro e he f hf eq
    exact only f hf e (mem_sdiff.mp he).1 (eq ▸ hit e he)
  have card := card_sdiff_add_card_eq_card sub
  have extra := card_sdiff_add_card_eq_card (touched_mono G A sub)
  have mono := charge_mono G A sub
  have a := charge_eq G A E
  have b := charge_eq G A F
  omega

variable [DecidableRel G.Adj]

/-- A row contributes to the charge exactly if it has an exceptional exit. -/
theorem exceptional_iff :
    excess G A (Q.erase x) < excess G A Q ↔
      ∃ y, (x,y) ∈ links G A Q ∧ ¬ Single G A (links G A Q) (x,y) := by
  constructor
  · intro lt
    by_contra! no
    apply lt.ne
    apply charge_eq_of_single (links_mono _ _ (erase_subset _ _))
    rintro ⟨u,v⟩ h
    obtain ⟨mem, miss⟩ := mem_sdiff.mp h
    by_cases hx : u = x
    · subst u
      exact no v mem
    obtain ⟨⟨uq, va⟩, adj⟩ := mem_links.mp mem
    exact (miss (mem_links.mpr ⟨⟨mem_erase.mpr ⟨hx,uq⟩, va⟩, adj⟩)).elim
  rintro ⟨y, hit, exc⟩
  exact lt_of_le_of_ne (excess_erase G A Q x) fun eq => exc (single_of_row_equal hit eq)

theorem exceptional_mono (sub : R ⊆ Q)
    (hit : excess G A (R.erase x) < excess G A R) :
    excess G A (Q.erase x) < excess G A Q := by
  obtain ⟨y, edge, bad⟩ := exceptional_iff.mp hit
  exact exceptional_iff.mpr ⟨y, links_mono _ _ sub edge, fun h =>
    bad (h.mono (links_mono _ _ sub))⟩

variable [Fintype V] {B H : Finset V}

/-- A second row always attains equality at a nonordinary unique five. -/
theorem Primary.second_release (h : Primary G B H) (hx : Hole B H x)
    (bound : G.degree x ≤ 9) (u : Unique G (insert x B) Q) (big : cost G (insert x B) = cost G B + 5) :
    ∃ y ∈ Q.erase x, cost G (insert x B) = cost G ((insert x B).erase y) + 5 := by
  let A := insert x B \ Q
  have xq := five_mem h.left u.sub u.five
  have formula := charge_formula u.sub u.five xq
  rw [erase_insert hx.1] at formula
  have diff := h.activation_gain hx u.no
  have eq : Q.erase x ∪ A = B := by
    have side : Q.erase x ∪ A = (insert x B).erase x := by
      unfold A
      ext v
      simp only [mem_union, mem_erase, mem_sdiff]
      have hv : v ∈ Q → v ∈ insert x B := fun hm => u.sub hm
      have hne : v ∉ Q → v ≠ x := fun h eq => h (eq.symm ▸ xq)
      tauto
    rwa [erase_insert hx.1] at side
  have d : Disjoint (Q.erase x) A :=
    disjoint_left.mpr fun _ hm hn => (mem_sdiff.mp hn).2 (mem_erase.mp hm).2
  have edge : (links G A Q).card = (links G A (Q.erase x)).card + degIn G A x := by
    rw [links_card, links_card, sum_erase_add _ _ xq]
  have cut : (Q.erase x).card = 4 := by rw [card_erase_of_mem xq, u.five.card_eq]
  by_cases pos : 0 < excess G A (Q.erase x)
  · obtain ⟨y, hy, hit⟩ := charge_detected pos
    exact ⟨y, hy, (h.nonordinary_iff hx u big (mem_erase.mp hy).2).mpr
      (exceptional_mono (erase_subset _ _) hit)⟩
  have le := h.hole_upper bound hx
  have deg : degIn G B x = 4 + degIn G A x := by
    rw [← eq, degIn_union d, clique_deg u.five xq]
  have count := card_le_card (touched_mono G A (links_mono G A (erase_subset x Q)))
  have full := charge_eq G A (links G A Q)
  have smaller := charge_eq G A (links G A (Q.erase x))
  change cost G (insert x B) + max 1 (excess G A (Q.erase x)) = cost G B + 4 + excess G A Q at formula
  unfold excess at pos formula
  omega

end BK9.V3.Partition
