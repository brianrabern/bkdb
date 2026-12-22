import EdgeLifts

/-! # The next display in a family reduction -/

namespace BK9.V3
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S Z : Finset V} {t : V → Finset V} {m : V → V} {x u : V}

/-- The original rows represented by a vertex of the contracted graph.
A mark is named by the protected tip and also represents its mate. -/
def markRep (Z : Finset V) (m : V → V) (v a : V) := a = v ∨ (v ∈ Z ∧ a = m v)

/-- The identified mate and all triangle rows are deleted. -/
def survives (Z : Finset V) (t : V → Finset V) (m : V → V) (v : V) :=
  ∀ x ∈ Z, v ≠ m x ∧ v ∉ t x

namespace TerminalFamily
variable (f : TerminalFamily G S Z t m)
include f

theorem apart (hx : x ∈ Z) (hu : u ∈ Z) (ne : u ≠ x) :
    display (t u) u (m u) ⊆ LowTriangle.rest S (t x) x (m x) := by
  intro v hv
  exact mem_sdiff.mpr ⟨(f.terminal _ hu).sub hv,
    Finset.disjoint_left.mp (f.disjoint _ hu _ hx ne) hv⟩

theorem stays (hx : x ∈ Z) : survives Z t m x := by
  intro u hu
  by_cases eq : x = u
  · subst u
    exact ⟨(f.terminal _ hx).ne,(f.terminal _ hx).x_out⟩
  · have out := (mem_sdiff.mp (f.apart hu hx eq (mem_insert_self ..))).2
    simp only [mem_insert,not_or] at out
    exact out.2

theorem mates_injective : Set.InjOn m ↑Z := by
  intro x hx u hu eq
  by_contra ne
  exact Finset.disjoint_left.mp (f.disjoint _ hx _ hu ne)
    (mem_insert_of_mem (mem_insert_self ..)) (mem_insert_of_mem (mem_insert.mpr (.inl eq)))

theorem mark_unique {a v : V} (su : survives Z t m u) (sv : survives Z t m v)
    (ua : markRep Z m u a) (va : markRep Z m v a) : u = v := by
  rcases ua with rfl | ⟨hu,rfl⟩
  · exact va.resolve_right fun k => (su _ k.1).1 k.2
  · rcases va with eq | ⟨hv,eq⟩
    · exact ((sv _ hu).1 eq.symm).elim
    · exact f.mates_injective hu hv eq

theorem rep_step (hx : x ∈ Z) (v a : V) :
    markRep Z m v a ↔ ∃ i, markRep (Z.erase x) m v i ∧ tipRep x (m x) i a := by
  constructor
  · rintro (rfl | ⟨hv,rfl⟩)
    · exact ⟨_,.inl rfl,.inl rfl⟩
    · by_cases eq : v = x
      · subst v
        exact ⟨x,.inl rfl,.inr ⟨rfl,rfl⟩⟩
      · exact ⟨_,.inr ⟨mem_erase.mpr ⟨eq,hv⟩,rfl⟩,.inl rfl⟩
  · rintro ⟨i,(rfl | ⟨hv,rfl⟩),h⟩
    · rcases h with rfl | ⟨rfl,rfl⟩
      · exact .inl rfl
      · exact .inr ⟨hx,rfl⟩
    · rcases h with rfl | ⟨eq,_⟩
      · exact .inr ⟨(mem_erase.mp hv).2,rfl⟩
      · exact ((f.stays hx _ (mem_erase.mp hv).2).1 eq.symm).elim

theorem survivors_step (hx : x ∈ Z) (v : V) :
    v ∈ insert x (LowTriangle.rest S (t x) x (m x)) ∧ survives (Z.erase x) t m v ↔
    v ∈ S ∧ survives Z t m v := by
  constructor
  · rintro ⟨mem,sv⟩
    rcases mem_insert.mp mem with rfl | out
    · exact ⟨(f.terminal _ hx).hx,f.stays hx⟩
    obtain ⟨vs,no⟩ := mem_sdiff.mp out
    simp only [mem_insert,not_or] at no
    refine ⟨vs,?_⟩
    intro u hu
    by_cases eq : u = x
    · exact eq.symm ▸ no.2
    · exact sv _ (mem_erase.mpr ⟨eq,hu⟩)
  · rintro ⟨vs,sv⟩
    refine ⟨?_,fun u hu => sv _ (mem_erase.mp hu).2⟩
    by_cases eq : v = x
    · exact mem_insert.mpr (.inl eq)
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨vs,by
      simp only [mem_insert,not_or]; exact ⟨eq,sv _ hx⟩⟩)

theorem next (hx : x ∈ Z) (h : CriticalOn G S)
    [DecidableRel (LowTriangle.reduced G S (t x) x (m x)).Adj] :
    TerminalFamily (LowTriangle.reduced G S (t x) x (m x))
      (insert x (LowTriangle.rest S (t x) x (m x))) (Z.erase x) t m := by
  refine ⟨?_,fun _ hu _ hv => f.disjoint _ (mem_erase.mp hu).2 _ (mem_erase.mp hv).2⟩
  intro u hu
  obtain ⟨ne,hu⟩ := mem_erase.mp hu
  have inc := f.apart hx hu ne
  exact ((f.terminal _ hx).other_terminal h (inc (mem_insert_self ..))
    (inc (mem_insert_of_mem (mem_insert_self ..)))
    (fun _ hw => inc (mem_insert_of_mem (mem_insert_of_mem hw)))).mp (f.terminal _ hu)

end TerminalFamily
end BK9.V3
