import Mathlib.Data.Finset.Card

/-! # Exactly when two repairs suffice, independently of graph colouring -/

namespace ThreeEdges
open Finset
variable {I : Type} [DecidableEq I]

/-- If we fix d in two different ways, one can introduce a and the
other b only if R d a b. A repair can clear several obligations. -/
def TwoRepairs (L : Finset I) (R : I → I → I → Prop)
    {S : Type} (bad : S → I → Prop) : Prop :=
  ∀ s, ∀ d ∈ L, bad s d → ∃ t u, ¬ bad t d ∧ ¬ bad u d ∧
    ∀ a ∈ L, ∀ b ∈ L, ¬ bad s a → bad t a → ¬ bad s b → bad u b → R d a b

def Peels (L : Finset I) (R : I → I → I → Prop) : Prop :=
  ∀ U ⊆ L, U.Nonempty → ∃ d ∈ U,
    ∀ a ∈ U.erase d, ∀ b ∈ U.erase d, ¬ R d a b

/-- If deletion gets stuck, build a system with exactly one
violation per state. Each repair merely passes that violation on. -/
theorem two_repairs_iff (L : Finset I) (R : I → I → I → Prop) :
    Peels L R ↔ ∀ (S : Type) [Nonempty S] (bad : S → I → Prop),
      TwoRepairs L R bad → ∃ s, ∀ d ∈ L, ¬ bad s d := by
  classical
  constructor
  · intro peel S ne bad repair
    have solve (U : Finset I) (sub : U ⊆ L) : ∃ s, ∀ d ∈ U, ¬ bad s d := by
      induction U using Finset.strongInductionOn with
      | _ U ih =>
        by_cases pos : U.Nonempty
        · obtain ⟨d,hd,free⟩ := peel U sub pos
          obtain ⟨s,h⟩ := ih _ (erase_ssubset hd) ((erase_subset ..).trans sub)
          by_cases live : bad s d
          · obtain ⟨t,u,dt,du,pair⟩ := repair s d (sub hd) live
            by_contra! fail
            obtain ⟨a,ha,at'⟩ := fail t
            obtain ⟨b,hb,bu⟩ := fail u
            have ea := mem_erase.mpr ⟨show a ≠ d from fun e => dt (e ▸ at'),ha⟩
            have eb := mem_erase.mpr ⟨show b ≠ d from fun e => du (e ▸ bu),hb⟩
            exact free _ ea _ eb (pair _ (sub ha) _ (sub hb) (h _ ea) at' (h _ eb) bu)
          refine ⟨s,fun a k => ?_⟩
          by_cases eq : a = d
          · exact eq.symm ▸ live
          exact h _ (mem_erase.mpr ⟨eq,k⟩)
        exact ⟨Classical.choice ne,fun i h => (pos ⟨i,h⟩).elim⟩
    exact solve L Subset.rfl
  intro universal U sub pos
  by_contra! stuck
  let bad (s : ↥U) (i : I) := i = s.val
  let _ : Nonempty ↥U := ⟨⟨pos.choose,pos.choose_spec⟩⟩
  have repair : TwoRepairs L R bad := by
    intro s d _ live
    change d = s.val at live
    subst d
    obtain ⟨a,ha,b,hb,tr⟩ := stuck _ s.property
    obtain ⟨na,am⟩ := mem_erase.mp ha
    obtain ⟨nb,bm⟩ := mem_erase.mp hb
    refine ⟨⟨a,am⟩,⟨b,bm⟩,na.symm,nb.symm,?_⟩
    intro i _ j _ _ ia _ jb
    change i = a at ia
    change j = b at jb
    rwa [ia,jb]
  obtain ⟨s,h⟩ := universal _ bad repair
  exact h _ (sub s.property) rfl

#print axioms two_repairs_iff
end ThreeEdges
