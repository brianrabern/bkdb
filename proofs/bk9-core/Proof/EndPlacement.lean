import UnmarkedSide

/-! # Additional node and label inputs used for low candidates in XV §§5–6 -/

namespace BK9.V3.Slots
open Finset SimpleGraph HighLabels BK9.V3.Partition Displays.WitnessPlacement
open scoped Classical
variable {A N V : Type*} [DecidableEq V] [Fintype V]
    {F : Restriction A N V} {G J : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj]
    {s : A} {S T : Finset V} {P : Finset (Finset V)}
    {x y u v : V} {X Y n : N} {M : MovingFamily G F}

/-- These properties precede the analysis at the common minimum. They
include the cap for three candidates which need not all be high. -/
structure EndPlacement (M : MovingFamily G F) : Prop where
  separate : CandidateSeparation G F
  opposite : ∀ {s n l}, l ∈ F.family.occupied s n →
    ∀ a ∈ (F.site n).carrier \ F.H s, G.Adj l a
  nonlarge : ∀ {s J S P Q a n}, M.occurs s J S P → Q ∈ P → a ∈ Q →
    (F.site n).seven = true → a ∉ (F.site n).carrier
  cap : ∀ {s J S P u a b c i j k} [DecidableRel J.Adj], M.occurs s J S P →
    u ∈ lowPart J 4 S → a ≠ b → a ≠ c → b ≠ c →
    a ∈ F.family.occupied s i → b ∈ F.family.occupied s j → c ∈ F.family.occupied s k →
    J.Adj u a → J.Adj u b → J.Adj u c →
    u ∈ (F.site i).carrier ∨ u ∈ (F.site j).carrier ∨ u ∈ (F.site k).carrier

namespace MovingFamily
variable (M)
include M
omit [DecidableRel J.Adj] in

theorem carrier_limit (hx : F.family.high s X x) :
    ((F.site X).carrier ∩ F.H s).card ≤ if (F.site X).seven then 3 else 2 := by
  have four := M.nodes.four _ _ _ hx
  have order := (F.site X).order
  have := card_sdiff_add_card_inter (F.site X).carrier (F.H s)
  split at order <;> split <;> first | contradiction | omega

omit [DecidableRel J.Adj] in
theorem carrier_full (hx : F.family.high s X x)
    (sat : F.family.occupancy X = if (F.site X).seven then 3 else 2) :
    F.family.occupied s X = (F.site X).carrier ∩ F.H s := by
  have sub : F.family.occupied s X ⊆ (F.site X).carrier ∩ F.H s :=
    fun _ hy => mem_inter.mpr ⟨in_carrier (F.family.within s X hy),(mem_inter.mp hy).2⟩
  apply eq_of_subset_of_card_le sub
  rw [F.family.size,sat]
  exact M.carrier_limit hx

omit [DecidableRel J.Adj] in
theorem three_members (hx : F.family.high s X x) (yx : y ∈ (F.site X).carrier)
    (ux : u ∈ (F.site X).carrier) (yh : y ∈ F.H s) (uh : u ∈ F.H s)
    (xy : x ≠ y) (xu : x ≠ u) (yu : y ≠ u) : (F.site X).seven = true := by
  have sub : ({x,y,u} : Finset V) ⊆ (F.site X).carrier ∩ F.H s :=
    insert_subset (mem_inter.mpr ⟨in_carrier hx.2,F.high_mem _ _ hx.1⟩)
      (insert_subset (mem_inter.mpr ⟨yx,yh⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨ux,uh⟩)))
  have le := (card_le_card sub).trans (M.carrier_limit hx)
  rw [card_eq_three.mpr ⟨_,_,_,xy,xu,yu,rfl⟩] at le
  split at le
  · assumption
  · omega

end MovingFamily
end BK9.V3.Slots
