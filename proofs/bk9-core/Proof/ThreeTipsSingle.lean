import ThreeTipsPersistence
import ThreeTipsTransfer
import Partition.JointStarts
import HistoriesThree

/-! A353 v2 VIII §4. If there is a twin the remaining two starts force
another partial contact. This works even on the very same counted node. -/

namespace BK9.V3.Partition
open Finset Static Inactive Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D U Q R X : Finset V}
  {T : V → Finset V} {x y z u v a b i : V} {p q : Position V}
  {l k : Lift V}

namespace ReceiptTriple
variable (e : ReceiptTriple G J k.state W v X) (s : WitnessGroups G J p k.state D W U T)
  (j : Joint G p D l k)
include e s j

theorem external_of_start (hx : x ∈ X) (st : GroupStart G p k.state D x) :
    Histories.External G p D l k v x := by
  obtain ⟨hi,_,edge,miss⟩ := e.each x hx
  obtain ⟨I,c,eq,mem⟩ := st.index (k := k) s.min
  exact ⟨j.starter s.min st,(s.high hi).mem,s.witness.edges edge,
    I,c,mem,by rw [eq];exact miss⟩

theorem no_twin (hv : v ∈ W) (hx : x ∈ X) (a : EdgeTwin G k.state x z) : False := by
  have size : (X.erase x).card = 2 := by rw [card_erase_of_mem hx,e.size]
  have ext (y) (hy : y ∈ X.erase x) : Histories.External G p D l k v y :=
    e.external_of_start s j (mem_erase.mp hy).2 (e.remaining s hv hx a _ hy)
  obtain ⟨part,count⟩ := e.twin_contact s hv hx a
  exact Histories.two_counted s.min j s.witness hv size.ge ext (e.eligible s)
    (a.stays s.min j.stage j.back) part count

theorem all_external (hv : v ∈ W) (x) (hx : x ∈ X) : Histories.External G p D l k v x := by
  apply e.external_of_start s j hx
  by_contra no
  obtain ⟨z,twin⟩ := s.nonstarter (e.each _ hx).1 (e.each _ hx).2.1 no
  exact e.no_twin s j hv hx twin

end ReceiptTriple
end BK9.V3.Partition
