import ReservedOn

/-! # Residual rows and tips in a graph reduced to a five

Here G,S are N. The marks Z result from *another* contraction of disjoint
terminals of N. They are unrelated to the protected marks of M → N.
-/

namespace BK9.V3.MarkReduction
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G K : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel K.Adj] {S R Z : Finset V}
    {t : V → Finset V} {m : V → V} {a b c u v x y z : V}
    (p : MarkReduction G S Z t m K R)
include p

theorem tips_distinct (hx : x ∈ Z) (hy : y ∈ Z) (xy : x ≠ y)
    (xa : markRep Z m x a) (yb : markRep Z m y b) : a ≠ b :=
  fun eq => xy (p.family.mark_unique (p.family.stays hx) (p.family.stays hy) xa (eq.symm ▸ yb))

theorem pair_at (hx : x ∈ Z) (xa : markRep Z m x a) (xb : markRep Z m x b)
    (ne : a ≠ b) : LowTriangle G S (t x) a b := by
  rcases xa with rfl | ⟨_,rfl⟩ <;> rcases xb with rfl | ⟨_,rfl⟩
  · exact (ne rfl).elim
  · exact p.family.terminal _ hx
  · exact (p.family.terminal _ hx).swap
  · exact (ne rfl).elim

theorem other_tip (hx : x ∈ Z) (xa : markRep Z m x a) :
    ∃ b, markRep Z m x b ∧ LowTriangle G S (t x) a b := by
  rcases xa with rfl | ⟨_,rfl⟩
  · exact ⟨_,.inr ⟨hx,rfl⟩,p.family.terminal _ hx⟩
  · exact ⟨_,.inl rfl,(p.family.terminal _ hx).swap⟩

omit p [DecidableEq V] [DecidableRel G.Adj] [DecidableRel K.Adj] in
theorem only_other (xa : markRep Z m x a) (xb : markRep Z m x b)
    (xc : markRep Z m x c) (ba : b ≠ a) (ca : c ≠ a) : b = c := by
  rcases xa with rfl | ⟨_,rfl⟩ <;> rcases xb with rfl | ⟨_,rfl⟩ <;>
    rcases xc with rfl | ⟨_,rfl⟩ <;> first | rfl | exact (ba rfl).elim | exact (ca rfl).elim

variable (cl : CliqueOn K R)
include cl

theorem residual_tip (hu : u ∈ R \ Z) (hx : x ∈ Z) :
    ∃ a, markRep Z m x a ∧ G.Adj u a := by
  obtain ⟨ur,out⟩ := mem_sdiff.mp hu
  obtain ⟨i,a,ui,xa,e⟩ := (p.lifts.edge _ ur _ (p.marks hx)).mp
    (cl _ ur _ (p.marks hx) (fun eq => out (eq.symm ▸ hx)))
  have eq := ui.resolve_right (fun h => out h.1)
  exact ⟨a,xa,eq ▸ e⟩

theorem residual_low (hu : u ∈ R \ Z) (size : R.card = 5) : u ∈ lowPart G 4 S := by
  obtain ⟨ur,out⟩ := mem_sdiff.mp hu
  have eq := cl.degIn_add_one ur
  rw [p.unchanged _ ur out] at eq
  exact mem_filter.mpr ⟨p.sub ur,by omega⟩

theorem residual_edge (hu : u ∈ R \ Z) (hv : v ∈ R \ Z) (ne : u ≠ v) : G.Adj u v := by
  obtain ⟨ur,uo⟩ := mem_sdiff.mp hu
  obtain ⟨vr,vo⟩ := mem_sdiff.mp hv
  exact (p.unmarked ur vr uo vo).mp (cl _ ur _ vr ne)

theorem shared_neighbors (two : 2 ≤ Z.card) (hx : x ∈ Z) (xa : markRep Z m x a)
    (iso : ∀ z, HighAt G S z → ¬ G.Adj a z) :
    ∀ u ∈ S, G.Adj a u → ∃ z, HighAt G S z ∧ z ≠ a ∧ G.Adj u z := by
  intro u hu e
  by_cases hit : ∃ y ∈ Z, u ∈ t y
  · obtain ⟨y,hy,uy⟩ := hit
    have t' := p.family.terminal _ hy
    by_cases eq : y = a
    · exact ⟨_,p.tip_high hy (.inr ⟨hy,rfl⟩),eq ▸ t'.ne.symm,(t'.second _ uy).symm⟩
    exact ⟨_,p.tip_high hy (.inl rfl),eq,(t'.first _ uy).symm⟩
  have res : u ∈ R \ Z := by
    refine mem_sdiff.mpr ⟨(p.support _).mpr ⟨hu,?_⟩,fun uz => iso u (p.tip_high uz (.inl rfl)) e⟩
    intro z hz
    exact ⟨fun eq => iso u (p.tip_high hz (.inr ⟨hz,eq⟩)) e,fun k => hit ⟨z,hz,k⟩⟩
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (Z.erase x).card by rw [card_erase_of_mem hx]; omega)
  obtain ⟨ne,hy⟩ := mem_erase.mp hy
  obtain ⟨b,yb,f⟩ := p.residual_tip cl res hy
  exact ⟨b,p.tip_high hy yb,p.tips_distinct hy hx ne yb xa,f⟩

end BK9.V3.MarkReduction
