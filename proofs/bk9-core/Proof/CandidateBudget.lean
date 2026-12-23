import EndPlacement

/-! # Contacts at a low candidate when its node has a moving high -/

namespace BK9.V3.Slots.EndPlacement
open Finset SimpleGraph HighLabels BK9.V3.Partition Displays.WitnessPlacement
open scoped Classical
variable {A N V : Type*} [DecidableEq V] [Fintype V]
    {F : Restriction A N V} {G : SimpleGraph V} [DecidableRel G.Adj]
    {s : A} {x l u : V} {X : N} {M : MovingFamily G F}
    (e : EndPlacement M)
include e

theorem five (hx : F.family.high s X x) (hl : l ∈ F.family.occupied s X) :
    (anchors G (F.H s) l).card ≤ 5 := by
  have sub : anchors G (F.H s) l ∪ ((F.site X).carrier \ F.H s) ⊆ G.neighborFinset l := by
    intro v hv
    rw [G.mem_neighborFinset]
    exact (mem_union.mp hv).elim (fun h => (mem_anchors.mp h).2) (e.opposite hl _)
  have dis : Disjoint (anchors G (F.H s) l) ((F.site X).carrier \ F.H s) :=
    Finset.disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 (mem_anchors.mp h).1
  have le := (card_le_card sub).trans ((G.card_neighborFinset_eq_degree l).le.trans (M.bound _))
  rw [card_union_of_disjoint dis] at le
  have := M.nodes.four s X x hx
  omega

theorem external (hx : F.family.high s X x) (hl : l ∈ F.family.occupied s X) :
    (anchors G (F.H s) l \ F.family.pool X).card + F.family.occupancy X ≤ 6 := by
  let A := anchors G (F.H s) l \ F.family.pool X
  let B := (F.family.occupied s X).erase l
  have sub : A ∪ B ⊆ anchors G (F.H s) l := by
    intro v hv
    rcases mem_union.mp hv with mem | mem
    · exact (mem_sdiff.mp mem).1
    obtain ⟨ne,vo⟩ := mem_erase.mp mem
    exact mem_anchors.mpr ⟨(mem_inter.mp vo).2,M.nodes.clique X
      (F.family.within s X hl) (F.family.within s X vo) ne.symm⟩
  have dis : Disjoint A B :=
    Finset.disjoint_left.mpr fun _ h k => (mem_sdiff.mp h).2 (F.family.within s X (mem_erase.mp k).2)
  have le := (card_le_card sub).trans (e.five hx hl)
  rw [card_union_of_disjoint dis] at le
  have count : B.card + 1 = F.family.occupancy X :=
    (card_erase_add_one hl).trans (F.family.size s X)
  change A.card + _ ≤ _
  omega

theorem full_contains (hx : F.family.high s X x) (hl : l ∈ F.family.occupied s X)
    (full : F.family.occupancy X = 3) {T : Finset V} (three : T.card = 3)
    (sub : T ⊆ anchors G (F.H s) l) (dis : Disjoint T (F.family.pool X)) :
    T = anchors G (F.H s) l \ F.family.pool X := by
  apply eq_of_subset_of_card_le (fun _ ht => mem_sdiff.mpr ⟨sub ht,Finset.disjoint_left.mp dis ht⟩)
  have := e.external hx hl
  omega

end BK9.V3.Slots.EndPlacement
