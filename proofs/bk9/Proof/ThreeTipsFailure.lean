import ThreeTipsSingle
import ThreeTipsReceipts
import InactiveTransport

/-! A353 v2 VIII §§3–4. A failure of the actual cap gives three new
external contacts meeting the label bound in the three-contact test. -/

namespace BK9.V3.Partition
open Finset Static Inactive Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D U Q R X : Finset V}
  {T : V → Finset V} {x y z u v a b i : V} {p q : Position V}
  {l k : Lift V}

theorem Witness.failed_receipts (w : Witness G (k.state.H \ D) J W)
    (m : Reverse.Minimum G) (j : Joint G p D l k) (fail : ¬ LowReceipts G J k.state W) :
    ∃ v ∈ lowPart J 4 W, ∃ X : Finset V, X.card = 3 ∧
      (∀ u ∈ X, Histories.External G p D l k v u) ∧
      ∀ i R z, k.state.right i = some (R,z) → v ∈ R → (X ∩ R).card ≤ 1 := by
  obtain ⟨_,s⟩ := w.typeU_groups m j.stage.tied j.stage.declared
  have bad := mt s.receipt_cap_iff.mpr fail
  push Not at bad
  obtain ⟨v,hv,X,sz,all,_⟩ := bad
  have e : ReceiptTriple G J k.state W v X := ⟨sz,all⟩
  exact ⟨v,hv,X,sz,e.all_external s j (mem_filter.mp hv).1,
    fun _ _ _ lab _ => e.label_bound s _ _ _ lab⟩

end BK9.V3.Partition
