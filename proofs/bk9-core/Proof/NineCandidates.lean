import ExcludeFive

/-! # A mark whose moving tip cannot see a surviving high, XV §5 -/

namespace BK9.V3.Slots.Displays.WitnessPlacement
open Finset SimpleGraph HighLabels
open scoped Classical
variable {V N A : Type*} [DecidableEq V] {G J K : SimpleGraph V}
    [DecidableRel J.Adj] [DecidableRel K.Adj] {F : Restriction A N V} {D : Displays G F}
    {S R T : Finset V} {P : Finset (Finset V)} {t : V → Finset V} {m : V → V}
    {s : A} {x y u i : V} {n : N}
    (q : D.WitnessPlacement s J S P) (p : ProtectedReduction J S P t m K R)
    (size : R.card = 9) (d : LowTriangle K R T x y) (clear : Disjoint T (protectedSet J S P))
    (ban : NoCandidateLow F J S P) (hi : i ∈ protectedSet J S P)
    (away : ∀ a, HighAt K R a → ¬ J.Adj (m i) a)
include q p size d clear ban hi away

theorem extras_at_nine (xn : x ∈ F.family.pool n) (hu : u ∈ F.family.occupied s n) (ne : u ≠ x) :
    F.moving s u ∧ D.red u := by
  obtain ⟨hx,hy⟩ := p.tips d
  have un := F.family.within s n hu
  obtain ⟨us,xu⟩ := q.touch (p.off hx) xn (in_carrier un) (mem_inter.mp hu).2 ne.symm
  by_cases mate : ∃ z ∈ protectedSet J S P, u = m z
  · obtain ⟨z,hz,rfl⟩ := mate
    have pair := q.terminal (p.family.terminal _ hz).swap
    obtain ⟨Q,hQ,zQ⟩ := (mem_protected.mp hz).2
    exact ⟨(D.tip _ _ un _ _ pair).1,z,⟨s,pair⟩,fun _ => q.fixed hQ zQ⟩
  have ur : u ∈ R := by
    apply (p.support _).mpr
    exact ⟨us,fun z hz => ⟨fun eq => mate ⟨z,hz,eq⟩,
      fun ut => q.fixed (p.label _ hz).1 (mem_insert_of_mem ut) un⟩⟩
  have out : u ∉ protectedSet J S P := by
    intro marked
    obtain ⟨Q,hQ,uQ⟩ := (mem_protected.mp marked).2
    exact q.fixed hQ uQ un
  have ul : u ∈ LowTriangle.rest R T x y := by
    apply mem_sdiff.mpr
    refine ⟨ur,?_⟩
    simp only [mem_insert,not_or]
    exact ⟨ne,fun eq => d.missing ((p.restore_high hx hy).mpr (eq ▸ xu)),
      fun ut => q.positions.fixed_triangle p d ut out n un⟩
  have il := p.marks_in_four d clear hi
  have contact := (d.low_four p.critical size).2.1 _ il _ ul (fun eq => out (eq ▸ hi))
  rcases p.unmarked_link hi ur out contact with ⟨iu,_⟩ | ⟨iu,_⟩
  · obtain ⟨a,ha,ai⟩ := (d.four_contacts p.critical size p.cap il).2
    have e := (p.split_at hi ha ai.symm).resolve_right (away _ ha)
    exact (ban hi (p.off ha) e (p.restore_low (d.four_contacts p.critical size p.cap ul).1 out)
      iu n un).elim
  · obtain ⟨k,_,mk⟩ := q.moving (p.mate_off hi)
    have eq := q.same (p.mate_off hi) us iu mk un
    subst k
    have e := (q.touch (p.mate_off hi) mk (in_carrier xn) (q.inside (p.sub hx.1))
      (((p.support _).mp hx.1).2 _ hi).1.symm).2
    exact (away x hx e).elim

variable [Fintype V] [Fintype N] [DecidableEq N] {blocked : N → Finset V}
    (sol : Matching.Solution F.family D.matching blocked s) (vis : D.Visible s K R)
include sol vis

theorem no_away : False := by
  obtain ⟨hx,hy⟩ := p.tips d
  obtain ⟨n,xn⟩ := vis.moving x hx
  obtain ⟨k,yk⟩ := vis.moving y hy
  have ts := D.terminal_slots sol p.critical p.cap vis
  exact (ts.mandatory d).elim
    (D.red_extras sol xn yk (vis.terminal d) (fun _ hu ne =>
      q.extras_at_nine p size d clear ban hi away xn.2 hu ne))
    (D.red_extras sol yk xn (vis.terminal d.swap) (fun _ hu ne =>
      q.extras_at_nine p size d.swap clear ban hi away yk.2 hu ne))

omit away in
theorem moving_contact : ∃ a, HighAt K R a ∧ J.Adj (m i) a := by
  by_contra! none
  exact q.no_away p size d clear ban hi none sol vis

omit away in
theorem no_arrow_nine (edge : DisplayEdges J S P m) {j} (hj : j ∈ protectedSet J S P) :
    ¬ Arrow J m j i := by
  intro e
  exact q.no_away p size d clear ban hi
    (fun _ h => p.arrow_locked edge hj hi e (p.off h)) sol vis

end BK9.V3.Slots.Displays.WitnessPlacement
