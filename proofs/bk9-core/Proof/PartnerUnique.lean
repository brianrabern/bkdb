import ThirdSite
import HistoriesReentry
import LaterWitness

/-! # XIII. Partner uniqueness in the actual restricted family -/
namespace BK9.V3.Partition.MovingSystem
open Finset SimpleGraph Slots
variable {V : Type} [DecidableEq V] [Fintype V] {G J I : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj] [DecidableRel I.Adj]
    (A : MovingSystem G) {s t : A.State} {X Y Z : A.Node}
    {S T U W : Finset V} {P Q : Finset (Finset V)} {x y z : V}

theorem protected_partner (occ : A.family.occurs s J S P) (d : LowTriangle J S T x y)
    (occ' : A.family.occurs t I W Q) (e : LowTriangle I W U x z)
    (xn : x ∈ A.restriction.family.pool X) (label : insert y T ∈ P) : y = z := by
  obtain ⟨u,hu⟩ := Slots.MovingFamily.intersecting_rows occ d occ' e
  obtain ⟨ut,uu⟩ := mem_inter.mp hu
  rcases Slots.MovingFamily.tip_or_label occ' e with ⟨k,zk⟩ | other
  · have term : MovingTerminal A.family t I W Q U x z X k := ⟨occ',e,xn,zk⟩
    exact (Finset.disjoint_left.mp (term.disjoint_book A.model A.min occ label)
      (mem_insert_of_mem ut) uu).elim
  rcases A.model.fixed_labels A.min occ occ' label other with eq | dis
  · have mem : y ∈ insert z U := eq ▸ mem_insert_self ..
    exact (mem_insert.mp mem).resolve_right fun h => (A.family.apart
      (show A.family.pair s x y from ⟨J,_,S,P,T,occ,d⟩)).2
        ((A.family.inputs occ').witness.edges (e.first _ h))
  exact (Finset.disjoint_left.mp dis (mem_insert_of_mem ut) (mem_insert_of_mem uu)).elim

omit [DecidableRel J.Adj] [DecidableRel I.Adj] in
theorem partner_unique : A.family.PartnerUnique := by
  intro X x xn s t y z pair first
  obtain ⟨J,dec,S,P,T,occ,d⟩ := pair
  obtain ⟨I,dec',W,Q,U,occ',e⟩ := first
  rcases Slots.MovingFamily.tip_or_label occ d with ⟨Y,yn⟩ | label
  case inr => exact A.protected_partner occ d occ' e xn label
  rcases Slots.MovingFamily.tip_or_label occ' e with ⟨Z,zn⟩ | label
  case inr => exact (A.protected_partner occ' e occ d xn label).symm
  have a : MovingTerminal A.family s J S P T x y X Y := ⟨occ,d,xn,yn⟩
  have b : MovingTerminal A.family t I W Q U x z X Z := ⟨occ',e,xn,zn⟩
  by_contra ne
  have eq := a.same_triangle b A.model A.min A.later_comparisons ne
  subst U
  exact A.three_sites A.later_comparisons A.reentry a b (a.partner_site b A.model A.min ne) ne

end BK9.V3.Partition.MovingSystem
