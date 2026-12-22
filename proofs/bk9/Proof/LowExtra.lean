import PureColour

/-! # X §5 and XI. Charges above the base at a grouped low -/

namespace BK9.V3.Static
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S Q A B : Finset V} {P : Finset (Finset V)} {v w : V}

structure Cliques (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) : Prop extends StaticCore G S P where
  clique : ∀ Q ∈ P, CliqueOn G Q

def extra (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (P : Finset (Finset V))
    (v : V) := charge G S P v - if v ∈ eightLows G S P then 1 else 0

def extras (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (P : Finset (Finset V))
    (A : Finset V) := ∑ v ∈ A, extra G S P v

theorem extras_mono (sub : A ⊆ B) : extras G S P A ≤ extras G S P B :=
  sum_le_sum_of_subset sub

theorem extras_union (dis : Disjoint A B) :
    extras G S P (A ∪ B) = extras G S P A + extras G S P B := sum_union dis

theorem extra_le (hv : v ∈ A) : extra G S P v ≤ extras G S P A :=
  single_le_sum (f := extra G S P) (fun _ _ => Nat.zero_le _) hv

theorem free_extra (hv : v ∈ ungrouped S P) : extra G S P v = charge G S P v := by
  rw [extra,ite_eq_right (disjoint_left.mp Eights.low_disjoint hv),Nat.sub_zero]

namespace Cliques
variable (m : Cliques G S P)
include m

theorem exterior_degree_low (lo : v ∈ lowPart G 4 S) (q : Q ∈ P) (vq : v ∈ Q) :
    degIn (exterior G P) (lowPart G 4 S) v + Q.card = 3 + charge G S P v := by
  have same : anchors (exterior G P) S v = anchors G (S \ Q) v := by
    ext z
    rw [mem_anchors,mem_anchors,mem_sdiff]
    change _ ∧ (G.Adj v z ∧ z ∉ group P v) ↔ _
    rw [m.group_eq q vq]
    tauto
  have ex := degIn_union (G := exterior G P) (StaticCore.high_low (G := G) (S := S)) v
  rw [m.partition,degIn,same] at ex
  change degIn G (S \ Q) v = receipts G S P v + degIn (exterior G P) (lowPart G 4 S) v at ex
  have h := degIn_union (G := G) (disjoint_sdiff (s := Q) (t := S)) v
  rw [union_sdiff_of_subset (m.support _ q),(mem_filter.mp lo).2] at h
  have := (m.clique _ q).degIn_add_one vq
  have := m.low_charge lo
  omega

theorem extra_eight (hv : v ∈ eightLows G S P) :
    charge G S P v = 1 + extra G S P v ∧
    degIn (exterior G P) (lowPart G 4 S) v = extra G S P v := by
  obtain ⟨q,vq⟩ := m.on_group (Eights.low_position hv)
  obtain ⟨lo,four⟩ := mem_filter.mp hv
  have := m.exterior_degree_low lo q vq
  rw [extra,ite_eq_left hv]
  omega

theorem extra_seven (lo : v ∈ lowPart G 4 S) (q : Q ∈ P) (vq : v ∈ Q) (three : Q.card = 3) :
    charge G S P v = extra G S P v ∧
    degIn (exterior G P) (lowPart G 4 S) v = extra G S P v := by
  have := m.exterior_degree_low lo q vq
  have no : v ∉ eightLows G S P := by
    intro hit
    have k := (mem_filter.mp hit).2
    rw [m.group_eq q vq,three] at k
    contradiction
  rw [extra,ite_eq_right no]
  omega

theorem account : weight G S P S =
    (sevenHighs G S P).card + 2 * (smallHighs G S P).card + (singleHighs G S P).card +
      (eightLows G S P).card + extras G S P (lowPart G 4 S) := by
  have point (v) (_ : v ∈ lowPart G 4 S) : charge G S P v =
      (if v ∈ eightLows G S P then 1 else 0) + extra G S P v := by
    by_cases k : v ∈ eightLows G S P
    · rw [ite_eq_left k]
      exact (m.extra_eight k).1
    simp [extra,k]
  have eq : ((lowPart G 4 S).filter fun v => v ∈ eightLows G S P) = eightLows G S P := by
    ext v
    rw [mem_filter]
    exact and_iff_right_of_imp (fun h => (mem_filter.mp h).1)
  rw [m.charge_split,weight,sum_congr rfl point,sum_add_distrib,← card_filter,eq,extras]
  omega

theorem three_or_four (zero : (smallHighs G S P).card = 0) (q : Q ∈ P) :
    Q.card = 3 ∨ Q.card = 4 := by
  obtain ⟨x,xq,hi⟩ := m.contains _ q
  have := m.size _ q
  by_contra! no
  have k : x ∈ smallHighs G S P := mem_filter.mpr ⟨hi,by rw [m.group_eq q xq];omega⟩
  rw [card_eq_zero.mp zero] at k
  exact notMem_empty _ k

theorem external_low (zero : (smallHighs G S P).card = 0)
    (lo : v ∈ lowPart G 4 S) (pos : v ∈ S \ ungrouped S P) :
    degIn (exterior G P) (lowPart G 4 S) v = extra G S P v := by
  obtain ⟨q,vq⟩ := m.on_group pos
  rcases m.three_or_four zero q with k | k
  · exact (m.extra_seven lo q vq k).2
  exact (m.extra_eight (mem_filter.mpr ⟨lo,k⟩)).2

theorem four_group (s : (sevenHighs G S P).card = 0) (t : (smallHighs G S P).card = 0) :
    FourCliques G S P := by
  refine ⟨m.toStaticCore,m.clique,?_⟩
  intro Q q
  apply (m.three_or_four t q).resolve_left
  intro three
  obtain ⟨x,xq,hi⟩ := m.contains _ q
  have k : x ∈ sevenHighs G S P := mem_filter.mpr ⟨hi,by rw [m.group_eq q xq,three]⟩
  rw [card_eq_zero.mp s] at k
  exact notMem_empty _ k

end Cliques
end BK9.V3.Static
