import Partition.Multiple

/-!
# A353 v2 IV §2. Exterior incidences at the five

Charge one unit for each edge to the exterior and refund one unit for
each counted exterior component touched. The charge is zero exactly when
every edge goes singly to a counted component.
-/

namespace BK9.V3.Partition

open Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {A Q R T : Finset V} {E F : Finset (V × V)} {e : V × V}

noncomputable def touched (G : SimpleGraph V) (A : Finset V) (E : Finset (V × V)) := by
  classical
  exact (counted G A).filter fun T => ∃ e ∈ E, e.2 ∈ T

@[simp] theorem mem_touched : T ∈ touched G A E ↔ T ∈ counted G A ∧ ∃ e ∈ E, e.2 ∈ T := by
  classical
  simp [touched]

noncomputable def charge (G : SimpleGraph V) (A : Finset V) (E : Finset (V × V)) :=
  E.card - (touched G A E).card

def Single (G : SimpleGraph V) (A : Finset V) (E : Finset (V × V)) (e : V × V) : Prop :=
  ∃ T ∈ counted G A, e.2 ∈ T ∧ ∀ f ∈ E, f.2 ∈ T → f = e

theorem touched_mono (G : SimpleGraph V) (A : Finset V) (sub : E ⊆ F) :
    touched G A E ⊆ touched G A F := by
  intro T ht
  obtain ⟨count, e, he, mem⟩ := mem_touched.mp ht
  exact mem_touched.mpr ⟨count, e, sub he, mem⟩

theorem touched_le (G : SimpleGraph V) (A : Finset V) (E : Finset (V × V)) :
    (touched G A E).card ≤ E.card := by
  classical
  rcases isEmpty_or_nonempty V with empty | nonempty
  · have emp : touched G A E = ∅ := eq_empty_of_forall_notMem fun T h => by
      obtain ⟨_, e, _⟩ := mem_touched.mp h
      exact empty.false e.1
    simp [emp]
  choose! pick inside mem using
    (fun T (h : T ∈ touched G A E) => (mem_touched.mp h).2)
  apply card_le_card_of_injOn pick (fun _ h => inside _ h)
  intro T ht U hu eq
  exact counted_unique (mem_touched.mp ht).1 (mem_touched.mp hu).1
    (mem T ht) (eq.symm ▸ mem U hu)

theorem charge_eq (G : SimpleGraph V) (A : Finset V) (E : Finset (V × V)) :
    charge G A E + (touched G A E).card = E.card :=
  Nat.sub_add_cancel (touched_le G A E)

theorem charge_mono (G : SimpleGraph V) (A : Finset V) (sub : E ⊆ F) :
    charge G A E ≤ charge G A F := by
  have extra : touched G A F \ touched G A E ⊆ touched G A (F \ E) := by
    intro T ht
    obtain ⟨mem, outside⟩ := mem_sdiff.mp ht
    obtain ⟨count, e, he, hit⟩ := mem_touched.mp mem
    have no : e ∉ E := fun h => outside (mem_touched.mpr ⟨count, e, h, hit⟩)
    exact mem_touched.mpr ⟨count, e, mem_sdiff.mpr ⟨he, no⟩, hit⟩
  have diff := (card_le_card extra).trans (touched_le G A _)
  have edge := card_sdiff_add_card_eq_card sub
  have comps := card_sdiff_add_card_eq_card (touched_mono G A sub)
  have first := charge_eq G A F
  have second := charge_eq G A E
  omega

theorem single_of_equal (he : e ∈ E)
    (eq : charge G A (E.erase e) = charge G A E) : Single G A E e := by
  have before := charge_eq G A E
  have after := charge_eq G A (E.erase e)
  have size := card_erase_add_one he
  have lt : (touched G A (E.erase e)).card < (touched G A E).card := by omega
  obtain ⟨T, ht, no⟩ := exists_mem_notMem_of_card_lt_card lt
  obtain ⟨count, f, hf, hit⟩ := mem_touched.mp ht
  have only : ∀ f ∈ E, f.2 ∈ T → f = e := by
    intro z hz h
    by_contra ne
    exact no (mem_touched.mpr ⟨count, z, mem_erase.mpr ⟨ne, hz⟩, h⟩)
  exact ⟨T, count, only _ hf hit ▸ hit, only⟩

theorem charge_zero : charge G A E = 0 ↔ ∀ e ∈ E, Single G A E e := by
  constructor
  · intro h e he
    apply single_of_equal he
    have := charge_mono G A (erase_subset e E)
    omega
  intro all
  classical
  choose! T count mem only using all
  have le : E.card ≤ (touched G A E).card := by
    apply card_le_card_of_injOn T
    · exact fun e he => mem_touched.mpr ⟨count e he, e, he, mem e he⟩
    intro e he f hf eq
    exact only f hf e he (eq ▸ mem e he)
  exact Nat.sub_eq_zero_of_le le

variable [DecidableRel G.Adj]

def links (G : SimpleGraph V) [DecidableRel G.Adj] (A Q : Finset V) :=
  (Q ×ˢ A).filter fun e => G.Adj e.1 e.2

omit [DecidableEq V] in
@[simp] theorem mem_links : e ∈ links G A Q ↔ (e.1 ∈ Q ∧ e.2 ∈ A) ∧ G.Adj e.1 e.2 := by
  simp [links]

omit [DecidableEq V] in
theorem links_mono (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (sub : R ⊆ Q) : links G A R ⊆ links G A Q := by
  intro e he
  obtain ⟨⟨hr, ha⟩, adj⟩ := mem_links.mp he
  exact mem_links.mpr ⟨⟨sub hr, ha⟩, adj⟩

omit [DecidableEq V] in
theorem links_card (G : SimpleGraph V) [DecidableRel G.Adj] (A Q : Finset V) :
    (links G A Q).card = ∑ x ∈ Q, degIn G A x := by
  unfold links
  rw [card_filter, sum_product]
  simp only [degIn, anchors, card_filter]

theorem link_charge_mono (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (sub : R ⊆ Q) : charge G A (links G A R) ≤ charge G A (links G A Q) :=
  charge_mono _ _ (links_mono _ _ sub)

/-- If deleting a row leaves the charge unchanged, all its exits are plain. -/
theorem single_of_row_equal (he : e ∈ links G A Q)
    (eq : charge G A (links G A (Q.erase e.1)) = charge G A (links G A Q)) :
    Single G A (links G A Q) e := by
  have sub : links G A (Q.erase e.1) ⊆ (links G A Q).erase e := by
    intro f hf
    exact mem_erase.mpr ⟨fun h => (mem_erase.mp (mem_links.mp hf).1.1).1
      (congrArg Prod.fst h), links_mono G A (erase_subset _ _) hf⟩
  exact single_of_equal he (le_antisymm (charge_mono _ _ (erase_subset _ _))
    (eq.ge.trans (charge_mono _ _ sub)))

end BK9.V3.Partition
