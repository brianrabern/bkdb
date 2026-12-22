import InactiveDescent
import ThreeTipsBounds

/-! XII §§3–4 at a given witness. Only two local estimates use VIII.
The type-U set and the labels of the witness are determined independently. -/
namespace BK9.V3.Partition
open Finset Static HighLabels
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D U Q R : Finset V}
  {T : V → Finset V} {x y z u v a b i : V} {p q : Position V}


/-- VIII §§2–4 at the low vertices of this specific witness. -/
abbrev LowReceipts (G J : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel J.Adj]
    (q : Position V) (W : Finset V) :=
  ∀ v ∈ lowPart J 4 W,
    Inactive.incoming J W (activeGroups G J q.B W (typeURows G J q W)) (typeURows G J q W) v ≤ 2

namespace Witness
variable (w : Witness G (q.H \ D) J W) (m : Reverse.Minimum G) (t : Tied G p q)
    (decl : Declared G q D) (sep : StartSeparation G p q D)
include w m t decl sep

theorem off_of_starts : OffSeparation G J q W := by
  obtain ⟨_,s⟩ := w.typeU_groups m t decl
  exact fun x hx y hy ox oy e => sep x y (s.off_start hx ox) (s.off_start hy oy) (w.edges e)

theorem labels_of_starts : HighLabels J W (protectedFours q J W) :=
  w.high_labels m t (w.off_of_starts m t decl sep)

theorem ore_of_estimates (cap : LowReceipts G J q W)
    (exclude : ∀ (K : SimpleGraph V) [DecidableRel K.Adj] (X : Finset V)
      (P : Finset (Finset V)), Static K X P → False) : FiveOreOn J W := by
  obtain ⟨_,data,threes⟩ := w.inactive_inputs m t decl sep cap
  exact data.ore_of_static threes exclude

theorem descent_of_estimates (cap : LowReceipts G J q W)
    (exclude : ∀ (K : SimpleGraph V) [DecidableRel K.Adj] (X : Finset V)
      (P : Finset (Finset V)), Static K X P → False) : Descent G J q D W :=
  w.descent m t (w.off_of_starts m t decl sep) (w.ore_of_estimates m t decl sep cap exclude)

end Witness

/-- Off-label highs in J on W, in the notation of the marked reduction. -/
noncomputable abbrev movingHighs (q : Position V) (J : SimpleGraph V) [DecidableRel J.Adj] (W : Finset V) :=
  highs J W \ protectedSet J W (protectedFours q J W)

theorem mem_movingHighs : x ∈ movingHighs q J W ↔ OffHigh J W (protectedFours q J W) x := by
  rw [movingHighs,mem_sdiff,protected_iff,off_high_iff]
  constructor
  · rintro ⟨h,k⟩
    have hi : HighAt J W x := mem_filter.mp h
    exact ⟨hi,by_contra fun n => k ⟨hi,n⟩⟩
  exact fun h => ⟨mem_filter.mpr h.1,fun k => k.2 h.2⟩

namespace Descent
variable (d : Descent G J q D W)
include d

/-- The closed moving-high neighbourhood is a clique of order at most three.
The bound uses only the low-split conclusion and the high-label condition. -/
theorem moving_clique (hx : x ∈ movingHighs q J W) :
    let C := insert x (anchors J (movingHighs q J W) x)
    CliqueOn J C ∧ C.card ≤ 3 := by
  obtain ⟨hi,off⟩ := mem_movingHighs.mp hx
  let A := anchors J (movingHighs q J W) x
  have tips (v) (h : v ∈ A) := mem_movingHighs.mp (mem_anchors.mp h).1
  have edge (v) (h : v ∈ A) : J.Adj x v := (mem_anchors.mp h).2
  have cl : CliqueOn J A := fun a ha b hb ne =>
    d.labels.outside a b x (tips _ ha).1 (tips _ hb).1 hi (tips _ ha).2 (tips _ hb).2 off
      ne (edge _ ha).symm (edge _ hb).symm
  refine ⟨extend_clique cl edge,?_⟩
  change (insert x A).card ≤ 3
  apply le_trans (card_insert_le ..)
  by_contra! big
  obtain ⟨S,sub,sz⟩ := exists_subset_card_eq (show 3 ≤ A.card by omega)
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp sz
  have ha := sub (show a ∈ ({a,b,c} : Finset V) by simp)
  have hb := sub (show b ∈ ({a,b,c} : Finset V) by simp)
  have hc := sub (show c ∈ ({a,b,c} : Finset V) by simp)
  exact bc (d.splits.adjacent_highs x a hi (tips _ ha).1 (edge _ ha)
    b (tips _ hb).1.1 c (tips _ hc).1.1 (edge _ hb) (cl _ ha _ hb ab)
    (edge _ hc) (cl _ ha _ hc ac))

theorem moving_contacts (m : Reverse.Minimum G) (t : Tied G p q)
    (sep : OffSeparation G J q W) (hx : x ∈ movingHighs q J W) :
    insert x (anchors J (movingHighs q J W) x) = highGroup G q.B x ∩ movingHighs q J W := by
  obtain ⟨hi,off⟩ := off_high_iff.mp (mem_movingHighs.mp hx)
  apply Subset.antisymm
  · refine insert_subset (mem_inter.mpr ⟨mem_highGroup ..,hx⟩) ?_
    intro v hv
    obtain ⟨h,e⟩ := mem_anchors.mp hv
    obtain ⟨vh,vo⟩ := off_high_iff.mp (mem_movingHighs.mp h)
    refine mem_inter.mpr ⟨?_,h⟩
    rw [highGroup,sep _ (mem_filter.mpr hi) _ (mem_filter.mpr vh) off vo e]
    exact mem_highGroup ..
  intro v hv
  obtain ⟨a,b⟩ := mem_inter.mp hv
  by_cases eq : v = x
  · exact mem_insert.mpr (.inl eq)
  have star := ((d.witness.enlarge sdiff_subset).completion_group m t hi.1 hi.2.ge).2.2
  exact mem_insert_of_mem (mem_anchors.mpr ⟨b,star v a (Ne.symm eq)⟩)

end Descent
end BK9.V3.Partition
