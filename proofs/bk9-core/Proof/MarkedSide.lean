import MarkedContacts

/-! # The occupied candidates at X and Z in the thirteen -/

namespace BK9.V3.Slots
open Finset SimpleGraph HighLabels BK9.V3.Partition Displays.WitnessPlacement
open scoped Classical
variable {A N V : Type*} [DecidableEq V] [Fintype V]
    {F : Restriction A N V} {G J : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel J.Adj]
    {s : A} {S U T : Finset V} {P : Finset (Finset V)}
    {p y x z a b c i : V} {X Z n : N} {M : MovingFamily G F}

structure MarkedSide (M : MovingFamily G F) (s : A) (J : SimpleGraph V)
    [DecidableRel J.Adj] (S : Finset V) (P : Finset (Finset V)) (U T : Finset V)
    (p y x z a b c : V) (X Z : N) : Prop where
  occurs : M.occurs s J S P
  shape : MarkedLayout J S P U T p y x z a b c
  left : F.family.high s X x
  mate : F.family.high s X y
  right : F.family.high s Z z

namespace MarkedSide
variable (f : MarkedSide M s J S P U T p y x z a b c X Z)
include f

theorem swap : MarkedSide M s J S P U T p y x z b a c X Z :=
  ⟨f.occurs,f.shape.swap,f.left,f.mate,f.right⟩

theorem pair : M.pair s x z := ⟨J,_,S,P,U,f.occurs,f.shape.old⟩

theorem diff : X ≠ Z := by
  rintro rfl
  exact (M.apart f.pair).2 (M.nodes.clique _ f.left.2 f.right.2 f.shape.old.ne)

theorem protected_fixed (n) : p ∉ F.family.pool n :=
  (M.positions f.occurs).fixed f.shape.label (mem_insert_self ..)

theorem red (uniq : M.PartnerUnique) : (M.displays uniq).red y :=
  ⟨p,⟨s,J,_,S,P,T,f.occurs,f.shape.fresh.swap⟩,f.protected_fixed⟩

theorem candidates_X : F.family.occupied s X ⊆ {x,y,c} := by
  have q := M.positions f.occurs
  intro u hu
  by_cases eq : y = u
  · exact mem_insert_of_mem (mem_insert.mpr (.inl eq.symm))
  have un := F.family.within s X hu
  obtain ⟨us,yu⟩ := q.touch f.shape.dy f.mate.2 (in_carrier un) (mem_inter.mp hu).2 eq
  have hit : u ∈ anchors J S y := mem_anchors.mpr ⟨us,yu⟩
  rw [f.shape.mate,mem_insert,mem_insert] at hit
  rcases hit with rfl | rfl | m
  · exact mem_insert_self ..
  · simp
  · exact (q.fixed f.shape.label (mem_insert_of_mem m) un).elim

theorem candidates_Z : F.family.occupied s Z ⊆ {z,a,b} := by
  have q := M.positions f.occurs
  intro u hu
  by_cases eq : z = u
  · exact mem_insert.mpr (.inl eq.symm)
  have un := F.family.within s Z hu
  obtain ⟨us,zu⟩ := q.touch f.shape.dz f.right.2 (in_carrier un) (mem_inter.mp hu).2 eq
  rcases f.shape.z_contacts us zu with m | m
  · exact (Finset.disjoint_left.mp (M.no_candidate_rows f.occurs f.shape.old.swap f.right.2) m un).elim
  simp only [mem_insert,mem_singleton] at m ⊢
  rcases m with rfl | rfl | rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)
  · exact (f.diff (q.same f.shape.dy us f.shape.yc f.mate.2 un)).elim

theorem member_c {n} (cn : c ∈ F.family.pool n) : X = n :=
  (M.positions f.occurs).same f.shape.dy (mem_filter.mp f.shape.c_low).1 f.shape.yc f.mate.2 cn

theorem member_a {n} (an : a ∈ F.family.pool n) : Z = n := by
  have ah := (M.positions f.occurs).inside (mem_filter.mp f.shape.a_low).1
  have ao : a ∈ F.family.occupied s n := mem_inter.mpr ⟨an,ah⟩
  have ax : X ≠ n := by
    rintro rfl
    have e := f.candidates_X ao
    simp only [mem_insert,mem_singleton] at e
    exact e.elim f.shape.left_ne fun g => g.elim (f.shape.low_ne (by simp) f.shape.dy.1) f.shape.ac
  have q := M.positions f.occurs
  have az : J.Adj z a := by
    rcases f.shape.table with ⟨_,e,_⟩ | ⟨h,_⟩ | ⟨_,_,e⟩
    · exact e
    · exact (ax (q.same f.shape.dx (mem_filter.mp f.shape.a_low).1 h f.left.2 an)).elim
    · exact e
  exact q.same f.shape.dz (mem_filter.mp f.shape.a_low).1 az f.right.2 an

end MarkedSide
end BK9.V3.Slots
