import ResidualRows

/-! # Excluding isolated tips via the discard bound, XV §4 -/

namespace BK9.V3.MarkReduction
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G K : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel K.Adj] {S R Z : Finset V}
    {t : V → Finset V} {m : V → V} {g : V → V → V} {E : V → Prop}
    {x y a b : V}
    (p : MarkReduction G S Z t m K R)
    (cov : ∀ u, HighAt G S u → ∃ z ∈ Z, markRep Z m z u)
    (rep : ∀ x ∈ Z, ∀ y, markRep Z m x (g x y))
    (adj : ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → G.Adj (g x y) (g y x))
include p cov rep adj

theorem isolated_of_unused (hx : x ∈ Z) (xa : markRep Z m x a)
    (unused : ∀ y ∈ Z, x ≠ y → g x y ≠ a) :
    ∀ z, HighAt G S z → ¬ G.Adj a z := by
  intro z hz e
  obtain ⟨y,hy,yz⟩ := cov z hz
  have ne : x ≠ y := ((p.lifts.edge _ (p.marks hx) _ (p.marks hy)).mpr ⟨_,_,xa,yz,e⟩).ne
  exact unused _ hy ne (p.lifts.unique _ (p.marks hx) _ (p.marks hy) _ _ _ _
    (rep _ hx y) (rep _ hy x) (adj _ hx _ hy ne) xa yz e).1

variable (cl : CliqueOn K R) (two : 2 ≤ Z.card) (slots : ReservedOn G S E)
include cl two slots

theorem rule_out_unused (cluster : HighClusters G S) (hx : x ∈ Z) (xa : markRep Z m x a)
    (unused : ∀ y ∈ Z, x ≠ y → g x y ≠ a) : False := by
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (Z.erase x).card by rw [card_erase_of_mem hx]; omega)
  obtain ⟨yx,hy⟩ := mem_erase.mp hy
  have xy := yx.symm
  have da := p.pair_at hx (rep _ hx y) xa (unused y hy xy)
  obtain ⟨b,yb,db⟩ := p.other_tip hy (rep _ hy x)
  have iso := p.isolated_of_unused cov rep adj hx xa unused
  have iso' : ∀ z, HighAt G S z → ¬ G.Adj b z := by
    apply p.isolated_of_unused cov rep adj hy yb
    intro z hz yz
    by_cases eq : x = z
    · subst z; exact db.ne
    have same := only_other xa (rep _ hx y) (rep _ hx z) (unused _ hy xy) (unused _ hz eq)
    have e := (p.same_tip cluster rep adj hx hy hz xy eq yz same).1
    exact e ▸ db.ne
  exact (slots.discard da db (adj _ hx _ hy xy)).elim
    (slots.isolated da.swap iso (p.shared_neighbors cl two hx xa iso))
    (slots.isolated db.swap iso' (p.shared_neighbors cl two hy yb iso'))

omit rep adj in
theorem all_paired (cluster : HighClusters G S) (hx : x ∈ Z) (xa : markRep Z m x a) :
    PairedHigh G S a := by
  obtain ⟨g,f,e⟩ := p.lift_ends cl
  refine ⟨p.tip_high hx xa,?_⟩
  by_contra none
  apply p.rule_out_unused cov f e cl two slots cluster hx xa
  intro y hy ne eq
  exact none ⟨_,p.tip_high hy (f _ hy x),eq ▸ e _ hx _ hy ne⟩

end BK9.V3.MarkReduction
