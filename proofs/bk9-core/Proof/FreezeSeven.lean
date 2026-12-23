import FinishService

/-! # XI §4. Extending a partial choice of seven-high colours -/

namespace BK9.V3.Static
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S C Q F : Finset V} {P : Finset (Finset V)} {u v x y a b : V} {c : V → ℕ}

def Copied (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) (c : V → ℕ) (F : Finset V) (x : V) :=
  ∃ a, Supplies G S P x a ∧ a ∉ F ∧ c x = c a

namespace Separate
variable (m : Separate G S P C)
include m

omit [Finite V] in
theorem unique_high (sx : x ∈ sevenHighs G S P) (hi : v ∈ highs G S)
    (same : group P v = group P x) : v = x :=
  m.inj (mem_filter.mpr ⟨hi,by rw [same,(mem_filter.mp sx).2]⟩) sx same

/-- Each seven not in F has already copied a supplier outside F. If a
new one can copy a fixed supplier, do so. If none can, every remaining
seven can copy inside F by assigning one common colour to all of F. -/
theorem freeze (F : Finset V) (sub : F ⊆ sevenHighs G S P)
    (col : GroupColour P (highs G S) c)
    (copied : ∀ x ∈ sevenHighs G S P, x ∉ F → Copied G S P c F x) :
    ∃ d, GroupColour P (highs G S) d ∧ (∀ z ∉ F, d z = c z) ∧
      ∀ x ∈ sevenHighs G S P, Served G S P d x := by
  induction F using Finset.strongInductionOn generalizing c with
  | _ F ih =>
  by_cases step : ∃ x ∈ F, ∃ a, Supplies G S P x a ∧ a ∉ F
  · obtain ⟨x,hx,a,h,off⟩ := step
    let f := Function.update c x (c a)
    have cf : GroupColour P (highs G S) f := m.copy col (sub hx) a h.1
    have old (z) (hz : z ∉ F) : f z = c z := Function.update_of_ne (fun e : z = x => hz (e.symm ▸ hx)) _ _
    have next (v) (sv : v ∈ sevenHighs G S P) (no : v ∉ F.erase x) :
        Copied G S P f (F.erase x) v := by
      by_cases eq : v = x
      · subst v
        exact ⟨a,h,fun k => off (mem_erase.mp k).2,by rw [old _ off];exact Function.update_self ..⟩
      have miss : v ∉ F := fun k => no (mem_erase.mpr ⟨eq,k⟩)
      obtain ⟨b,hb,k,same⟩ := copied v sv miss
      exact ⟨b,hb,fun h => k (mem_erase.mp h).2,by rw [old _ miss,old _ k,same]⟩
    obtain ⟨d,cd,keep,done⟩ := ih (F.erase x) (erase_ssubset hx)
      ((erase_subset ..).trans sub) cf next
    exact ⟨d,cd,fun v hv => (keep v (fun k => hv (mem_erase.mp k).2)).trans (old _ hv),done⟩
  let d (v) := if v ∈ F then 0 else c v
  have keep (v) (hv : v ∉ F) : d v = c v := ite_eq_right hv
  have cd : GroupColour P (highs G S) d := by
    constructor
    · intro v hv
      unfold d
      split
      · decide
      exact col.bound _ hv
    intro i hi j hj eq h
    by_cases a : i ∈ F
    · exact (m.unique_high (sub a) hj eq.symm).symm
    by_cases b : j ∈ F
    · exact m.unique_high (sub b) hi eq
    rw [keep _ a,keep _ b] at h
    exact col.proper _ hi _ hj eq h
  refine ⟨d,cd,keep,?_⟩
  intro x sx
  by_cases inF : x ∈ F
  · obtain ⟨a,ha⟩ := m.supplier sx
    have af : a ∈ F := by_contra fun k => step ⟨x,inF,a,ha,k⟩
    exact ha.served (m.pair sx) (by simp [d,inF,af])
  obtain ⟨a,h,off,eq⟩ := copied _ sx inF
  exact h.served (m.pair sx) (by rw [keep _ inF,keep _ off,eq])

theorem no_fixed (col : GroupColour P (highs G S) c) :
    ∃ d, GroupColour P (highs G S) d ∧ (∀ z ∈ eightHighs G S P, d z = c z) ∧
      ∀ x ∈ sevenHighs G S P, Served G S P d x := by
  obtain ⟨d,cd,keep,done⟩ := m.freeze _ Subset.rfl col (fun _ h no => False.elim (no h))
  exact ⟨d,cd,fun z hz => keep z (fun k => void_group k hz rfl),done⟩

theorem isolated (sx : x ∈ sevenHighs G S P) : Disjoint (mates P x) C := by
  by_contra no
  obtain ⟨c,col,_⟩ := m.prescribe_zero (empty_subset _) (by simp)
  obtain ⟨d,cd,_,done⟩ := m.no_fixed col
  exact m.complete cd done (.inl ⟨x,sx,no⟩)

theorem no_two_eights (free : u ∈ ungrouped S P) (ha : a ∈ eightHighs G S P)
    (hb : b ∈ eightHighs G S P) (ea : G.Adj u a) (eb : G.Adj u b) (ne : a ≠ b) : False := by
  have ah := (mem_filter.mp ha).1
  have bh := (mem_filter.mp hb).1
  obtain ⟨c,col,eq⟩ := m.prescribe_pair ah bh (m.different free ah bh ea eb ne)
  obtain ⟨d,cd,keep,done⟩ := m.no_fixed col
  exact m.complete cd done (.inr ⟨u,free,repeated ah bh ea eb ne
    (by rw [keep _ ha,keep _ hb,eq])⟩)

end Separate
end BK9.V3.Static
