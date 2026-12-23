import LastWitness

/-! # The layout of the single-mark thirteen, XV §5 -/

namespace BK9.V3
open Finset SimpleGraph HighLabels
variable {V : Type*} [DecidableEq V]

/-- The surviving tips x,z share U. The protected tip p and its moving
mate y share T. The other three lows are named a,b,c with c seeing y.
The displayed formulae are exact in the witness, before contraction. -/
structure MarkedLayout (J : SimpleGraph V) [DecidableRel J.Adj] (S : Finset V)
    (P : Finset (Finset V)) (U T : Finset V) (p y x z a b c : V) : Prop where
  old : LowTriangle J S U x z
  fresh : LowTriangle J S T p y
  label : insert p T ∈ P
  dx : OffHigh J S P x
  dz : OffHigh J S P z
  dy : OffHigh J S P y
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  low : ({a,b,c} : Finset V) ⊆ lowPart J 4 S
  clique : CliqueOn J {a,b,c}
  unmarked : ∀ u ∈ ({a,b,c} : Finset V), u ∉ T ∧ u ∉ U
  q : anchors J S p = insert a (insert b T)
  mate : anchors J S y = insert x (insert c T)
  left : J.Adj x y
  right : y ≠ z
  outside : x ∉ T ∧ y ∉ U
  table : (J.Adj x c ∧ J.Adj z a ∧ J.Adj z b) ∨
    (J.Adj x a ∧ J.Adj z b ∧ J.Adj z c) ∨
    (J.Adj x b ∧ J.Adj z c ∧ J.Adj z a)

variable {J : SimpleGraph V} [DecidableRel J.Adj] {S T U : Finset V}
    {P : Finset (Finset V)} {p y x z a b c i j k : V}

theorem high_contacts_eq (hi : HighAt J S i) (size : T.card = 3)
    (edges : ∀ u ∈ T, u ∈ S ∧ J.Adj i u) (ij : J.Adj i j) (ik : J.Adj i k)
    (js : j ∈ S) (ks : k ∈ S) (jt : j ∉ T) (kt : k ∉ T) (jk : j ≠ k) :
    anchors J S i = insert j (insert k T) := by
  symm
  apply eq_of_subset_of_card_le (insert_subset (mem_anchors.mpr ⟨js,ij⟩)
    (insert_subset (mem_anchors.mpr ⟨ks,ik⟩) (fun _ h => mem_anchors.mpr (edges _ h))))
  rw [card_insert_of_notMem (show j ∉ insert k T by simp [jk,jt]),card_insert_of_notMem kt,size]
  exact hi.2.le

namespace MarkedLayout
variable (f : MarkedLayout J S P U T p y x z a b c)
include f

theorem swap : MarkedLayout J S P U T p y x z b a c := by
  refine ⟨f.old,f.fresh,f.label,f.dx,f.dz,f.dy,f.ab.symm,f.bc,f.ac,?_,?_,?_,?_,f.mate,
    f.left,f.right,f.outside,?_⟩
  · rw [insert_comm b a]; exact f.low
  · rw [insert_comm b a]; exact f.clique
  · rw [insert_comm b a]; exact f.unmarked
  · rw [insert_comm b a]; exact f.q
  · rcases f.table with ⟨e,h,k⟩ | ⟨e,h,k⟩ | ⟨e,h,k⟩
    · exact .inl ⟨e,k,h⟩
    · exact .inr (.inr ⟨e,k,h⟩)
    · exact .inr (.inl ⟨e,k,h⟩)

end MarkedLayout
end BK9.V3
