import CriticalDensity

/-! # IX §2. Static groups, exterior edges and charges -/

namespace BK9.V3
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S X Q R : Finset V} {P : Finset (Finset V)} {u v : V}

namespace Static

def group (P : Finset (Finset V)) (v : V) := (P.filter (v ∈ ·)).biUnion id

theorem mem_group : u ∈ group P v ↔ ∃ Q ∈ P, v ∈ Q ∧ u ∈ Q := by
  simp [group,and_assoc]

theorem same_group : u ∈ group P v ↔ v ∈ group P u := by
  simp only [mem_group,and_comm]

/-- The edges not contained in a single group. -/
def exterior (G : SimpleGraph V) (P : Finset (Finset V)) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ v ∉ group P u
  symm := by
    constructor
    exact fun _ _ h => ⟨h.1.symm,fun k => h.2 (same_group.mp k)⟩
  loopless := by constructor; exact fun _ h => h.1.ne rfl

instance exteriorDecidable (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset (Finset V)) :
    DecidableRel (exterior G P).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj u v ∧ v ∉ group P u))

def highs (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :=
  S.filter fun v => degIn G S v = 5

def receipts (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) (v : V) := degIn (exterior G P) (highs G S) v

def charge (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) (v : V) :=
  if v ∈ highs G S then 4 - (group P v).card else 2 - receipts G S P v

def weight (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) (X : Finset V) := ∑ v ∈ X, charge G S P v

def eights (P : Finset (Finset V)) := P.filter fun Q => Q.card = 4

def eightLows (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (P : Finset (Finset V)) :=
  (lowPart G 4 S).filter fun v => (group P v).card = 4

def sevenHighs (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (P : Finset (Finset V)) :=
  (highs G S).filter fun v => (group P v).card = 3

def smallHighs (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (P : Finset (Finset V)) :=
  (highs G S).filter fun v => (group P v).card ≤ 2

def ungrouped (S : Finset V) (P : Finset (Finset V)) := S.filter fun v => group P v = ∅

end Static

open Static

/-- Static assumptions before the last two checks of XII §3. No low-low
adjacency within a group is required at this stage. -/
structure StaticCore (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (P : Finset (Finset V)) : Prop where
  critical : CriticalOn G S
  nonOre : ¬ FiveOreOn G S
  cap : ∀ v ∈ S, degIn G S v ≤ 5
  support : ∀ Q ∈ P, Q ⊆ S
  size : ∀ Q ∈ P, Q.card ≤ 4
  disjoint : ∀ Q ∈ P, ∀ R ∈ P, Q ≠ R → Disjoint Q R
  contains : ∀ Q ∈ P, ∃ v ∈ Q, v ∈ highs G S
  cover : ∀ v ∈ highs G S, ∃ Q ∈ P, v ∈ Q
  star : ∀ Q ∈ P, ∀ v ∈ Q, v ∈ highs G S → ∀ u ∈ Q, v ≠ u → G.Adj v u
  separate : ∀ v ∈ highs G S, ∀ u ∈ highs G S, G.Adj v u → u ∈ group P v
  low_cap : ∀ v ∈ lowPart G 4 S, receipts G S P v ≤ 2

/-- The full static data of IX §2. -/
structure Static (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (P : Finset (Finset V)) : Prop extends StaticCore G S P where
  clique : ∀ Q ∈ P, CliqueOn G Q
  single : ∀ Q ∈ P, Q.card = 4 → ∀ v ∈ S \ Q, degIn G Q v ≤ 1

namespace StaticCore
variable (m : StaticCore G S P)
include m

theorem group_eq (q : Q ∈ P) (vQ : v ∈ Q) : group P v = Q := by
  ext u
  rw [mem_group]
  constructor
  · rintro ⟨R,r,vr,ur⟩
    have eq : R = Q := by
      by_contra ne
      exact disjoint_left.mp (m.disjoint R r Q q ne) vr vQ
    exact eq ▸ ur
  · exact fun h => ⟨Q,q,vQ,h⟩

theorem group_mem (hv : v ∈ highs G S) : group P v ∈ P := by
  obtain ⟨Q,q,vq⟩ := m.cover v hv
  rw [m.group_eq q vq]
  exact q

theorem high_self (hv : v ∈ highs G S) : v ∈ group P v := by
  obtain ⟨Q,q,vq⟩ := m.cover v hv
  rw [m.group_eq q vq]
  exact vq

theorem high_or_low (hv : v ∈ S) : v ∈ highs G S ∨ v ∈ lowPart G 4 S := by
  have := m.cap v hv
  have := m.critical.min_degree hv
  simp only [highs,lowPart,mem_filter,hv,true_and]
  omega

omit [DecidableEq V] m in
theorem high_low : Disjoint (highs G S) (lowPart G 4 S) := by
  apply Finset.disjoint_left.mpr
  intro v hv lv
  have := (mem_filter.mp hv).2
  have := (mem_filter.mp lv).2
  omega

theorem partition : highs G S ∪ lowPart G 4 S = S := by
  exact Subset.antisymm (union_subset (filter_subset ..) (filter_subset ..))
    (fun _ h => mem_union.mpr (m.high_or_low h))

theorem group_degree (hv : v ∈ highs G S) :
    degIn G (group P v) v + 1 = (group P v).card := by
  have eq : anchors G (group P v) v = (group P v).erase v := by
    ext u
    rw [mem_anchors,mem_erase]
    exact ⟨fun k => ⟨k.2.ne.symm,k.1⟩,fun k => ⟨k.2,
      m.star _ (m.group_mem hv) v (m.high_self hv) hv u k.2 k.1.symm⟩⟩
  rw [degIn,eq,card_erase_add_one (m.high_self hv)]

theorem exterior_degree (hv : v ∈ highs G S) :
    degIn (exterior G P) S v = 2 + charge G S P v := by
  have eq : anchors (exterior G P) S v = anchors G (S \ group P v) v := by
    ext u
    rw [mem_anchors,mem_anchors,mem_sdiff]
    change u ∈ S ∧ G.Adj v u ∧ u ∉ group P v ↔ _
    tauto
  have d := degIn_union (G := G) (disjoint_sdiff (s := group P v) (t := S)) v
  rw [union_sdiff_of_subset (m.support _ (m.group_mem hv)),(mem_filter.mp hv).2] at d
  have := m.group_degree hv
  have := m.size _ (m.group_mem hv)
  rw [charge,ite_eq_left hv,degIn,eq]
  change degIn G (S \ group P v) v = _
  omega

theorem low_charge (hv : v ∈ lowPart G 4 S) :
    receipts G S P v + charge G S P v = 2 := by
  have nh : v ∉ highs G S := fun h => disjoint_left.mp high_low h hv
  have := m.low_cap v hv
  rw [charge,ite_eq_right nh]
  omega

end StaticCore
end BK9.V3
