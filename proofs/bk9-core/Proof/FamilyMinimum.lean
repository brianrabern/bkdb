import FamilyDisplays

/-! # A single slot minimum over all witnesses, XV §§2–4 -/

namespace BK9.V3.Slots.MovingFamily
open Finset SimpleGraph HighLabels BK9.V3.Partition
open scoped Classical
variable {A N V : Type*} [DecidableEq V] [Fintype V] [DecidableEq N] [Fintype N]
    {F : Restriction A N V} {G J K : SimpleGraph V}
    [DecidableRel G.Adj] {s : A} {S R : Finset V} {P : Finset (Finset V)}
    {t : V → Finset V} {m : V → V} (M : MovingFamily G F) (uniq : M.PartnerUnique)

/-- The same common minimum supplies the two conclusions for every
occurring witness and every protected reduction at the chosen state. -/
theorem common_small [Fintype A] :
    ∃ blocked s, Matching.Solution F.family (M.displays uniq).matching blocked s ∧
    ∀ {J S P} [DecidableRel J.Adj], M.occurs s J S P →
      ∀ {t m K R} [DecidableRel K.Adj], ProtectedReduction J S P t m K R →
        (R.card = 5 ∨ R.card = 9) ∧
        ∀ {T x y}, LowTriangle K R T x y → Disjoint T (protectedSet J S P) := by
  obtain ⟨blocked,s,sol⟩ := (M.displays uniq).realize
  obtain ⟨B,minimum⟩ := M.primary s
  refine ⟨blocked,s,sol,?_⟩
  intro J S P inst occ t m K R dK p
  have q := M.placement uniq occ
  have seen := M.recorded uniq occ p
  have untouched : ∀ {T x y}, LowTriangle K R T x y → Disjoint T (protectedSet J S P) :=
    fun d => q.untouched p sol seen (M.inputs occ).witness minimum M.bound M.nodes.seven d
  exact ⟨q.small_of_untouched p sol untouched,untouched⟩

/-- Nonvacuous output with an actual reduced witness and the order
formula for its parent. Larger parents are not implicitly excluded. -/
theorem exists_small [Fintype A] :
    ∃ (blocked : N → Finset V) (s : A) (J : SimpleGraph V) (_ : DecidableRel J.Adj)
      (S : Finset V) (P : Finset (Finset V)) (t : V → Finset V) (m : V → V)
      (K : SimpleGraph V) (_ : DecidableRel K.Adj) (R : Finset V),
      Matching.Solution F.family (M.displays uniq).matching blocked s ∧
      M.occurs s J S P ∧ ProtectedReduction J S P t m K R ∧
      (R.card = 5 ∨ R.card = 9) ∧ S.card = R.card + 4 * P.card ∧
      ∀ {T x y}, LowTriangle K R T x y → Disjoint T (protectedSet J S P) := by
  classical
  obtain ⟨blocked,s,sol,all⟩ := M.common_small uniq
  obtain ⟨J,S,P,occ⟩ := M.present s
  obtain ⟨B,h⟩ := M.primary s
  have i := M.inputs occ
  obtain ⟨t,m,K,dK,R,p⟩ := i.witness.contract_labels h M.bound i.labels i.ore
  obtain ⟨size,untouched⟩ := all occ p
  exact ⟨blocked,s,J,_,S,P,t,m,K,dK,R,sol,occ,p,size,p.size_labels,untouched⟩

end BK9.V3.Slots.MovingFamily
