import Partition.TipComparison
import TripleContacts
import CutExclusion

/-! A353 v2 XII §1. Occupied parts of a counted tree, with respect to the
actual witness edges. The occupied set need not be connected. -/

namespace BK9.V3.Partition.ThreeTips
open Finset

variable {V : Type} [DecidableEq V] {G J : SimpleGraph V} {A B C D U : Finset V} {p q : V}

/-- An end part of the occupied tree has at most one link to the rest of D. -/
def EndPart (J : SimpleGraph V) (D U : Finset V) (p q : V) : Prop :=
  ∀ u ∈ U, ∀ v ∈ D, v ∉ U → J.Adj u v → u = p ∧ v = q

def Leaf (J : SimpleGraph V) (D U : Finset V) : Prop :=
  U.Nonempty ∧ U.card ≤ 4 ∧ ∃ p q, EndPart J D U p q

theorem split_end (b : Bridge G A B p q) (e : J ≤ G)
    (inc : U ⊆ A ∪ B)
    (safe : ∀ u ∈ U ∩ A, ∀ v ∈ D, J.Adj u v → v ∈ U) :
    EndPart J D (U ∩ A) p q := by
  intro u hu v hv out adj
  have vu := safe u hu v hv adj
  exact b.only _ (mem_inter.mp hu).2 _ ((mem_union.mp (inc vu)).resolve_left
    (fun h => out (mem_inter.mpr ⟨vu,h⟩))) (e adj)

theorem descend (tree : Tree G C) (e : J ≤ G)
    (inc : U ⊆ C) (ne : U.Nonempty) (last : EndPart J D U p q) :
    ∃ S ⊆ U, Leaf J D S := by
  induction tree generalizing U p q with
  | node four =>
    exact ⟨U,Subset.rfl,ne,(card_le_card inc).trans four.card_eq.le,p,q,last⟩
  | @join A B a b _ _ bridge ih jh =>
    by_cases ha : U ⊆ A
    · exact ih ha ne last
    by_cases hb : U ⊆ B
    · exact jh hb ne last
    by_cases side : p ∈ A
    · obtain ⟨u,hu,out⟩ := not_subset.mp ha
      have hit : (U ∩ B).Nonempty :=
        ⟨u,mem_inter.mpr ⟨hu,(mem_union.mp (inc hu)).resolve_left out⟩⟩
      have step := split_end bridge.symm e (show U ⊆ B ∪ A by rw [union_comm];exact inc)
        (D := D) (by
          intro v hv w hw adj
          by_contra no
          exact disjoint_left.mp bridge.disj side
            ((last _ (mem_inter.mp hv).1 _ hw no adj).1 ▸ (mem_inter.mp hv).2))
      obtain ⟨S,sub,h⟩ := jh inter_subset_right hit step
      exact ⟨S,sub.trans inter_subset_left,h⟩
    obtain ⟨u,hu,out⟩ := not_subset.mp hb
    have hit : (U ∩ A).Nonempty :=
      ⟨u,mem_inter.mpr ⟨hu,(mem_union.mp (inc hu)).resolve_right out⟩⟩
    have step := split_end bridge e inc (D := D) (by
      intro v hv w hw adj
      by_contra no
      exact side ((last _ (mem_inter.mp hv).1 _ hw no adj).1 ▸ (mem_inter.mp hv).2))
    obtain ⟨S,sub,h⟩ := ih inter_subset_right hit step
    exact ⟨S,sub.trans inter_subset_left,h⟩

/-- Split at any tree link with occupied rows on both sides. On each
side descend away from that link until reaching a single node. -/
theorem leaves (tree : Tree G C) (e : J ≤ G) (inc : D ⊆ C) :
    D.card ≤ 4 ∨ ∃ S ⊆ D, ∃ T ⊆ D, Disjoint S T ∧ Leaf J D S ∧ Leaf J D T := by
  induction tree with
  | node four => exact .inl ((card_le_card inc).trans four.card_eq.le)
  | @join A B a b left right bridge ih jh =>
    by_cases ha : D ⊆ A
    · exact ih ha
    by_cases hb : D ⊆ B
    · exact jh hb
    obtain ⟨u,hu,nu⟩ := not_subset.mp ha
    obtain ⟨v,hv,nv⟩ := not_subset.mp hb
    have l : (D ∩ A).Nonempty :=
      ⟨v,mem_inter.mpr ⟨hv,(mem_union.mp (inc hv)).resolve_right nv⟩⟩
    have r : (D ∩ B).Nonempty :=
      ⟨u,mem_inter.mpr ⟨hu,(mem_union.mp (inc hu)).resolve_left nu⟩⟩
    obtain ⟨S,hs,s⟩ := descend left e inter_subset_right l
      (split_end bridge e inc (fun _ _ _ h _ => h))
    obtain ⟨T,ht,t⟩ := descend right e inter_subset_right r
      (split_end bridge.symm e (show D ⊆ B ∪ A by rw [union_comm];exact inc) (fun _ _ _ h _ => h))
    exact .inr ⟨S,hs.trans inter_subset_left,T,ht.trans inter_subset_left,
      bridge.disj.mono (hs.trans inter_subset_right) (ht.trans inter_subset_right),s,t⟩

end BK9.V3.Partition.ThreeTips
