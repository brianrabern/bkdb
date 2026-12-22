import Partition.ReplacementPool

/-! # A353 v2 VI §3. The one- and two-alternative bounds -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {i x y : V} {p q r : Position V} {R : Finset V}

noncomputable def options (G : SimpleGraph V) [DecidableRel G.Adj]
    (p q : Position V) : Finset V := by
  classical
  exact univ.filter (OptionAt G p q)

@[simp] theorem mem_options : x ∈ options G p q ↔ OptionAt G p q x := by
  classical
  simp [options]

theorem Chosen.options_eq (c : Chosen G p q) (walk : ReflTransGen (Restricted G p) q r) :
    options G p q = options G p r := by
  ext v
  rw [mem_options,mem_options]
  exact ⟨fun o => o.reached c walk,fun o => o.before walk⟩

theorem Ordinary.alternatives (a : Ordinary G q i x R) (m : Reverse.Minimum G)
    (c : Chosen G p q) :
    7 ≤ (R ∩ options G p q).card + (actual G p i).card ∧
    ((∀ y ∈ R, Permitted G (insert x R) y) →
      8 ≤ (R ∩ options G p q).card + (actual G p i).card) := by
  obtain ⟨D,sub,size,pool⟩ := a.pool m c.toBest
  have option (y : V) (hy : y ∈ D) (ok : Permitted G (insert x R) y) :
      y ∈ R ∩ options G p q :=
    mem_inter.mpr ⟨sub hy,mem_options.mpr
      (a.option_of_release m c (sub hy) (pool y hy).1 (pool y hy).2 ok)⟩
  constructor
  · have small : (D \ (R ∩ options G p q)).card ≤ 1 := by
      apply card_le_one.mpr
      intro u hu v hv
      obtain ⟨ud,ux⟩ := mem_sdiff.mp hu
      obtain ⟨vd,vx⟩ := mem_sdiff.mp hv
      exact permission_unique m a.unique.five (mem_insert_of_mem (sub ud))
        (mem_insert_of_mem (sub vd)) (fun ok => ux (option _ ud ok))
        (fun ok => vx (option _ vd ok))
    have eq := card_sdiff_add_card_inter D (R ∩ options G p q)
    have le := card_le_card (show D ∩ (R ∩ options G p q) ⊆ R ∩ options G p q
      from inter_subset_right)
    omega
  intro allow
  exact size.trans (Nat.add_le_add_right
    (card_le_card fun _ hy => option _ hy (allow _ (sub hy))) _)

theorem Ordinary.one (a : Ordinary G q i x R) (m : Reverse.Minimum G)
    (c : Chosen G p q) : 1 ≤ (R ∩ options G p q).card := by
  have := c.first.terminal.actual_bound m c.first.toReady i
  have := (a.alternatives m c).1
  omega

theorem Ordinary.two (a : Ordinary G q i x R) (m : Reverse.Minimum G)
    (c : Chosen G p q)
    (allow : (actual G p i).card = 6 → ∀ y ∈ R, Permitted G (insert x R) y) :
    2 ≤ (R ∩ options G p q).card := by
  have := c.first.terminal.actual_bound m c.first.toReady i
  obtain ⟨lo,hi⟩ := a.alternatives m c
  by_cases six : (actual G p i).card = 6
  · have := hi (allow six)
    omega
  omega

end BK9.V3.Partition
