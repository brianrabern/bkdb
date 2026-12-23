import LinkedSpare

/-! # The three fixed contacts of an ordinary low candidate, XV §6 -/

namespace BK9.V3.Slots.UnmarkedSide
open Finset SimpleGraph HighLabels BK9.V3.Partition Displays.WitnessPlacement
open scoped Classical
variable {A N V : Type*} [DecidableEq V] [Fintype V]
    {F : Restriction A N V} {G J : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj] {s : A} {S T : Finset V}
    {x z l u r v y a b : V} {X Z n : N} {M : MovingFamily G F}
    (f : UnmarkedSide M s J S T x z l u r v X Z)
    (hl : l ∈ F.family.occupied s X) (two : F.family.occupancy X = 2)
include f

theorem all_clique : CliqueOn J {l,u,r,v} := by
  have h := (M.inputs f.occurs).witness.critical
  rw [← f.frame.all_rows h]
  exact (f.frame.terminal.low_four h f.frame.size).2.1

theorem in_rows (ha : a ∈ ({l,u,r,v} : Finset V)) :
    a ∈ S ∧ a ≠ x ∧ a ≠ z ∧ a ∉ T := by
  rw [← f.frame.all_rows (M.inputs f.occurs).witness.critical] at ha
  simpa only [LowTriangle.rest,mem_sdiff,mem_insert,not_or] using ha

theorem row_contacts (ha : a ∈ ({l,u,r,v} : Finset V)) (e : J.Adj a b) (bs : b ∈ S) :
    b ∈ ({x,z,l,u,r,v} : Finset V) := by
  simp only [mem_insert,mem_singleton]
  by_cases bt : b ∈ T
  · have d := f.frame.terminal
    have m : a ∈ anchors J S b := mem_anchors.mpr ⟨(f.in_rows ha).1,e.symm⟩
    rw [d.neighbors bt] at m
    have hit := (mem_erase.mp m).2
    simp only [mem_insert] at hit
    obtain ⟨_,ax,az,out⟩ := f.in_rows ha
    exact (hit.elim ax fun m => m.elim az out).elim
  by_cases bx : b = x
  · exact .inl bx
  by_cases bz : b = z
  · exact .inr (.inl bz)
  have br : b ∈ LowTriangle.rest S T x z := mem_sdiff.mpr ⟨bs,by simp [bx,bz,bt]⟩
  rw [f.frame.all_rows (M.inputs f.occurs).witness.critical] at br
  exact .inr (.inr (by simpa only [mem_insert,mem_singleton] using br))

theorem triple : ({u,r,v} : Finset V).card = 3 := by
  have h := (M.inputs f.occurs).witness.critical
  exact card_eq_three.mpr ⟨u,r,v,f.frame.swap_left.lr h,f.frame.swap_left.swap_right.lr h,
    f.frame.rs,rfl⟩

theorem outer (ha : a ∈ ({u,r,v} : Finset V)) : a ≠ l ∧ a ∈ anchors G (F.H s) l := by
  have w := (M.inputs f.occurs).witness
  have ne : a ≠ l := by
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact f.frame.lu.symm
    · exact (f.frame.lr w.critical).symm
    · exact (f.frame.swap_right.lr w.critical).symm
  exact ⟨ne,mem_anchors.mpr ⟨w.sub (f.in_rows (mem_insert_of_mem ha)).1,
    w.edges (f.all_clique _ (mem_insert_self ..) _ (mem_insert_of_mem ha) ne.symm)⟩⟩

include hl two

theorem pair_pool : F.family.occupied s X = {x,l} := by
  symm
  apply eq_of_subset_of_card_le (insert_subset f.occupied (singleton_subset_iff.mpr hl))
  rw [card_pair f.frame.left.2.ne,F.family.size,two]

theorem fixed (sep : CandidateSeparation G F) (ha : a ∈ ({u,r,v} : Finset V)) :
    ∀ n, a ∉ F.family.pool n := by
  obtain ⟨al,ea⟩ := f.outer ha
  obtain ⟨ah,la⟩ := mem_anchors.mp ea
  intro k ak
  have ao : a ∈ F.family.occupied s k := mem_inter.mpr ⟨ak,ah⟩
  have eq := sep hl ao la
  subst k
  rw [f.pair_pool hl two,mem_insert,mem_singleton] at ao
  exact ao.elim (f.in_rows (mem_insert_of_mem ha)).2.1 al

theorem external_rows (e : EndPlacement M) :
    ({u,r,v} : Finset V) ⊆ anchors G (F.H s) l \ F.family.pool X :=
  fun _ ha => mem_sdiff.mpr ⟨(f.outer ha).2,f.fixed hl two e.separate ha X⟩

theorem not_plain (e : EndPlacement M) : ¬ M.plain X l := by
  intro plain
  have w := (M.inputs f.occurs).witness
  apply M.plain_external e plain f.moving hl
  refine ⟨_,f.external_rows hl two e,⟨?_,f.triple⟩⟩
  exact fun _ ha _ hb ne => w.edges (f.all_clique _ (mem_insert_of_mem ha) _
    (mem_insert_of_mem hb) ne)

theorem extra_bound (e : EndPlacement M) {U : Finset V} (sub : U ⊆ anchors G (F.H s) l)
    (dis : Disjoint U (F.family.pool X)) : (U \ {u,r,v}).card ≤ 1 := by
  have ext := f.external_rows hl two e
  have add : ({u,r,v} : Finset V) ∪ U ⊆ anchors G (F.H s) l \ F.family.pool X :=
    union_subset ext (fun _ ha => mem_sdiff.mpr ⟨sub ha,Finset.disjoint_left.mp dis ha⟩)
  have le := card_le_card add
  have eq := card_union_of_disjoint (show Disjoint ({u,r,v} : Finset V) (U \ {u,r,v}) from
    Finset.disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha)
  rw [union_sdiff_self_eq_union] at eq
  have := e.external f.moving hl
  have := f.triple
  omega

end BK9.V3.Slots.UnmarkedSide
