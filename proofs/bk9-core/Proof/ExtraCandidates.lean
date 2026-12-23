import WitnessPlacement

/-! # Extra occupied candidates at an isolated tip are red, XV §4 -/

namespace BK9.V3.Slots.Displays.WitnessPlacement
open Finset SimpleGraph HighLabels
open scoped Classical
variable {V N A : Type*} [DecidableEq V] {G J K : SimpleGraph V}
    [DecidableRel J.Adj] [DecidableRel K.Adj] {F : Restriction A N V} {D : Displays G F}
    {S R T : Finset V} {P : Finset (Finset V)} {t : V → Finset V} {m : V → V}
    {s : A} {x y u : V} {n : N}
    (q : D.WitnessPlacement s J S P) (p : ProtectedReduction J S P t m K R)

theorem in_carrier (hx : x ∈ F.family.pool n) : x ∈ (F.site n).carrier :=
  (F.site n).ref_sub (mem_inter.mp hx).1

include q p

theorem extra_red (hx : HighAt K R x) (xn : x ∈ F.family.pool n)
    (iso : ∀ z, HighAt K R z → ¬ K.Adj x z)
    (shared : ∀ u ∈ R, K.Adj x u → ∃ z, HighAt K R z ∧ z ≠ x ∧ K.Adj u z)
    (hu : u ∈ F.family.occupied s n) (ne : u ≠ x) : F.moving s u ∧ D.red u := by
  have un := F.family.within s n hu
  obtain ⟨us,xu⟩ := q.touch (p.off hx) xn (in_carrier un) (mem_inter.mp hu).2 ne.symm
  by_cases mate : ∃ z ∈ protectedSet J S P, u = m z
  · obtain ⟨z,hz,rfl⟩ := mate
    have d := p.family.terminal _ hz
    have pair := q.terminal d.swap
    obtain ⟨Q,hQ,zQ⟩ := (mem_protected.mp hz).2
    exact ⟨(D.tip _ _ un _ _ pair).1,z,⟨s,pair⟩,fun _ => q.fixed hQ zQ⟩
  have ur : u ∈ R := by
    apply (p.support _).mpr
    refine ⟨us,fun z hz => ⟨fun eq => mate ⟨z,hz,eq⟩,?_⟩⟩
    exact fun ut => q.fixed (p.label _ hz).1 (mem_insert_of_mem ut) un
  have out : u ∉ protectedSet J S P := by
    intro marked
    obtain ⟨Q,hQ,uQ⟩ := (mem_protected.mp marked).2
    exact q.fixed hQ uQ un
  obtain ⟨y,hy,ny,uy⟩ := shared u ur ((p.restore_tip ur out hx).mpr xu.symm).symm
  obtain ⟨k,_,yk⟩ := q.moving (p.off hy)
  have eq := q.same (p.off hy) us ((p.restore_tip ur out hy).mp uy).symm yk un
  subst k
  have xy := (q.touch (p.off hx) xn (in_carrier yk) (q.inside (p.sub hy.1)) ny.symm).2
  exact (iso _ hy ((p.restore_high hx hy).mpr xy)).elim

variable [Fintype N] [Fintype V] [DecidableEq N] {blocked : N → Finset V}

theorem isolated (sol : Matching.Solution F.family D.matching blocked s)
    (vis : D.Visible s K R) (d : LowTriangle K R T x y)
    (iso : ∀ z, HighAt K R z → ¬ K.Adj x z)
    (shared : ∀ u ∈ R, K.Adj x u → ∃ z, HighAt K R z ∧ z ≠ x ∧ K.Adj u z) :
    ¬ D.exceptional x := by
  obtain ⟨hx,hy⟩ := p.tips d
  obtain ⟨n,xn⟩ := vis.moving x hx
  obtain ⟨k,yk⟩ := vis.moving y hy
  exact D.red_extras sol xn yk (vis.terminal d)
    (fun _ hu ne => q.extra_red p hx xn.2 iso shared hu ne)

end BK9.V3.Slots.Displays.WitnessPlacement
